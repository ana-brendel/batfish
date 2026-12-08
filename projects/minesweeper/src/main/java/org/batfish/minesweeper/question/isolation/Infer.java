package org.batfish.minesweeper.question.isolation;

import com.google.common.annotations.VisibleForTesting;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.minesweeper.bdd.BDDRoute;
import org.batfish.minesweeper.bdd.TransferBDD;
import org.batfish.minesweeper.bdd.TransferReturn;
import org.batfish.minesweeper.question.reachability.Path;
import org.batfish.minesweeper.question.verificationutilities.BgpSteps;
import org.batfish.minesweeper.question.verificationutilities.Edge;
import org.batfish.minesweeper.question.verificationutilities.Invariant;
import org.batfish.minesweeper.question.verificationutilities.Location;
import org.batfish.minesweeper.question.verificationutilities.Node;
import org.batfish.minesweeper.question.verificationutilities.RouteStep;
import org.batfish.minesweeper.utils.Tuple;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Queue;
import java.util.Set;

import static com.google.common.base.Preconditions.checkArgument;
import static org.batfish.minesweeper.bdd.TransferBDD.isRelevantForDestination;
import static org.batfish.minesweeper.bdd.TransferBDDUtils.lessPreferredThanBgp;
import static org.batfish.minesweeper.question.verificationutilities.Invariant.strongestCommonImplicant;
import static org.batfish.minesweeper.question.verificationutilities.NetworkInfo.getRouteExample;

public class Infer {
  private static final Logger LOGGER = LogManager.getLogger(Infer.class);
  private final TransferBDD tbdd;

  private final Map<String, Node> nodes;
  private final Set<Edge> edges;

  private final Map<Edge, RoutingPolicy> imports;
  private final Map<Edge, RoutingPolicy> exports;

  private final Map<Location, Invariant> targets = new HashMap<>();
  private final Map<Location, Invariant> checkedAssumptions;
  private final Map<Location, Invariant> enforcedAssumptions;
  private final Map<Node, BDD> lessPreferredByNode = new HashMap<>();
  private final Queue<Location> working = new LinkedList<>();
  // private final InferenceLoopQueue working = new InferenceLoopQueue();
  private final Map<Location, Invariant> inferred = new HashMap<>();

  private final Map<Tuple<String,RoutingPolicy>, List<TransferReturn>> computedPathsCache = new HashMap<>();

  /// BGP's own processing of routes over each session, and the steps built from it, per edge
  private BgpSteps bgpSteps;
  /// Whether routes that BGP's loop prevention drops are excused (see withoutLoopPrevention)
  private boolean loopPrevention = true;
  private final Map<Edge, RouteStep> sendSteps = new HashMap<>();
  private final Map<Edge, RouteStep> sentProtocolSteps = new HashMap<>();
  private final Map<Edge, List<RouteStep>> postExportSteps = new HashMap<>();
  private final Map<Edge, RouteStep> receiveSteps = new HashMap<>();

  /// Whether to compute care sets (see useCareSets), and the care set at each location reachable
  /// from the checked assumptions once computed
  private boolean careSetsWanted = false;
  private @Nullable Map<Location, CareSet> careSets = null;

  /// The restriction to the prefixes of interest, if any (see restrictToPrefix)
  private @Nullable PrefixRestriction prefixRestriction = null;

  /// Inference counterexample, used for when we infer false within the network
  public record CounterExample(Location location, Invariant post, Location cause) {}

  /// Stores useful results collected during invariant inference
  public static class Result {
    public final boolean verified;
    public final Map<Location, Invariant> invariants;
    public final Optional<CounterExample> counter;
    public final Map<Location, Bgpv4Route> checks;
    /// The locations whose invariant allows none of the routes that can reach them: false, or with
    /// care sets in use, false on the care set there (see useCareSets); locations no route can
    /// reach are left out
    public final Set<Location> allowingNoRoute;
    public final Map<BDD, String> cache = new HashMap<>();

    public Result(
        boolean verified,
        Map<Location, Invariant> invariants,
        Optional<CounterExample> counter,
        Map<Location, Bgpv4Route> checks,
        Set<Location> allowingNoRoute) {
      this.verified = verified;
      this.invariants = invariants;
      this.counter = counter;
      this.checks = checks;
      this.allowingNoRoute = allowingNoRoute;
    }

    public boolean inferredTrue() {
      if (counter.isEmpty()) {
        return invariants.values().stream().anyMatch(Invariant::isTrue);
      }
      return false;
    }

    public Map<Location, String> strings() {
      Map<Location, String> strings = new HashMap<>();
      invariants.forEach((loc, inv) -> strings.put(loc, inv.toString(false, this.cache)));
      return strings;
    }
  }

  public Infer(
      @Nonnull Path.Context context, @Nonnull Map<String, Node> nodes, @Nonnull Set<Edge> edges) {
    this.tbdd = context.tbdd();
    this.bgpSteps = new BgpSteps(this.tbdd);
    this.imports = context.imports();
    this.exports = context.exports();
    this.checkedAssumptions = context.checkedAssumptions();
    this.enforcedAssumptions = context.enforcedAssumptions();
    this.nodes = nodes;
    this.edges = edges;
  }

  public Map<Location, Invariant> getTargets() {
    return this.targets;
  }

  /// Records, for each node, the routes less preferred than every route that can reach it (see
  /// relaxByPreference), replacing any recorded before. Does not consume the given invariants.
  public void addPreferenceRestrictions(@Nonnull Map<Node, Invariant> reachableGood) {
    lessPreferredByNode.values().forEach(BDD::free);
    lessPreferredByNode.clear();
    reachableGood.forEach(
        (node, inv) -> {
          BDD lessPreferred = lessPreferredThanBgp(inv.getBDD(), tbdd);
          if (prefixRestriction != null) {
            BDD restricted = prefixRestriction.apply(lessPreferred);
            lessPreferred.free();
            lessPreferred = restricted;
          }
          lessPreferredByNode.put(node, lessPreferred);
        });
  }

  /// An invariant at a node only has to hold for routes that could actually be selected there,
  /// so it can be weakened to allow anything that is less preferred than the good route.
  private Invariant relaxByPreference(Location loc, Invariant inv) {
    if (!(loc instanceof Node node)) {
      return inv;
    }
    BDD lessPreferred = lessPreferredByNode.get(node);
    if (lessPreferred == null) {
      return inv;
    }
    return new Invariant(tbdd, inv.getBDDCopy().orWith(lessPreferred.id()));
  }

  /**
   * Add a property to be verified at provided location. If provided a node, this will add the node
   * that we've created which includes all IP addresses that may be associated with it.
   *
   * @param loc location for invariant to hold at
   * @param inv invariant to hold
   * @return updated Verified object
   */
  public Infer addProperty(Location loc, Invariant inv) {
    checkArgument(
        loc instanceof Edge || loc instanceof Node,
        "Only implementations of Location that should be provided are nodes or edges.");

    if (loc instanceof Edge edge) {
      assert edges.contains(edge) || edges.contains(edge.flipEdge())
          : "Infer.addProperty() - Edge is not within network.";
      assert edge.hasSrcNode()
          : "Infer.addProperty() - Cannot verify property on edge with out of network source";
      targets.put(loc, inv);
    } else {
      Node node = (Node) loc;
      assert nodes.containsKey(node.getName())
          : "Infer.addProperty() - Node provided "
              + node
              + " not within network. We cannot verify a property on a node that is not within our network.";
      Invariant relaxed = relaxByPreference(node, inv);
      if (relaxed != inv) {
        inv.free();
      }
      targets.put(node, relaxed);
    }
    return this;
  }

  /// Initializes all target invariants
  private void initializeInvariants() {
    for (Location location : targets.keySet()) {
      // we don't expect the target to be in the inferred map
      assert !inferred.containsKey(location);
      inferred.putIfAbsent(
          location, restricted(freeOutsideCare(location, this.targets.get(location).copy())));
      working.add(location);
    }
    for (Location location : enforcedAssumptions.keySet()) {
      if (location instanceof Edge edge && !edge.hasDstNode()) {
        assert !inferred.containsKey(location);
        inferred.putIfAbsent(
            location,
            restricted(freeOutsideCare(location, this.enforcedAssumptions.get(location).copy())));
        working.add(location);
      }
    }
  }

  private boolean checksFalseAssumption(Location location) {
    return checkedAssumptions.containsKey(location) && checkedAssumptions.get(location).isFalse();
  }

  private Invariant getWeakestPrecondition(Invariant post, RoutingPolicy policy) {
    if (policy == null) {
      return post.copy();
    }
    if (prefixRestriction != null && !policy.getStatements().isEmpty()) {
      cacheRestrictedPaths(policy);
    }
    return restricted(post.weakestPrecondition(policy, true, computedPathsCache));
  }

  /// BGP's own processing of routes over a session (see BgpSteps), cached per edge: the sender's
  /// processing before its export policy
  private RouteStep sendStep(Edge edge) {
    return sendSteps.computeIfAbsent(edge, bgpSteps::send);
  }

  /// The protocol a route gets from the sender's pre-export processing, after its export policy
  private RouteStep sentProtocolStep(Edge edge) {
    return sentProtocolSteps.computeIfAbsent(edge, bgpSteps::sentProtocol);
  }

  /// BGP's transformations after the sender's export policy
  private List<RouteStep> postExportSteps(Edge edge) {
    return postExportSteps.computeIfAbsent(edge, e -> bgpSteps.postExport(e, true));
  }

  /// The receiver's processing before its import policy, including the routes that loop
  /// prevention drops
  private RouteStep receiveStep(Edge edge) {
    return receiveSteps.computeIfAbsent(edge, bgpSteps::receive);
  }

  /// Leaves each invariant free outside the care set at its location (see LoopStateCareSets): an
  /// over-approximation of the values that routes there can have for the state that BGP's loop
  /// prevention and route reflection use, computed forward from the checked assumptions. Every
  /// invariant is ORed with the complement of its location's care set, and is true wherever no
  /// route can reach. A location the forward analysis did not cover keeps its invariant as is, so
  /// a gap in the analysis costs size, not soundness.
  ///
  /// This gives the same answer for every check. A backward step only reads an invariant at the
  /// routes that the step can produce from routes in the care set before it, which the forward
  /// analysis puts in the care set after it; and every checked assumption lies in the care set at
  /// its location. Requirements that are false are judged on the care set too (see
  /// allowsNoRoute). Call before run.
  public void useCareSets() {
    careSetsWanted = true;
  }

  /// Leaves BGP's loop prevention out of inference: no route is excused because a receiver would
  /// drop it for its AS path, cluster list or originator ID (see BgpSteps.receive), and no care
  /// sets are computed, since they describe only the state loop prevention uses (and the protocol).
  /// Without those excuses, inferred invariants are stronger, so verification stays sound, but it
  /// can report violations that only loop prevention rules out. It saves the cost of the excuses
  /// and care sets where loop prevention cannot matter to the property. Call before run.
  public void withoutLoopPrevention() {
    loopPrevention = false;
    bgpSteps = new BgpSteps(tbdd, false);
  }

  /// The care set at each location the forward analysis covers (false where no route can reach),
  /// once run has computed them (see useCareSets); empty otherwise
  @VisibleForTesting
  Map<Location, BDD> getCareSets() {
    if (careSets == null) {
      return Map.of();
    }
    Map<Location, BDD> sets = new HashMap<>();
    careSets.forEach((location, care) -> sets.put(location, care._care));
    return sets;
  }

  /// The invariant, made true outside the care set at the location, if care sets are in use and
  /// the location has one; consumes it
  private Invariant freeOutsideCare(Location location, Invariant invariant) {
    if (careSets == null) {
      return invariant;
    }
    CareSet care = careSets.get(location);
    if (care == null || care.isEverything()) {
      return invariant;
    }
    BDD relaxed = care.freeOutside(invariant.getBDD());
    invariant.free();
    return new Invariant(tbdd, relaxed);
  }

  /// Whether the invariant allows none of the routes that can reach the location: false, or with
  /// care sets in use, false on the care set there. A location that no route can reach does not
  /// count, since nothing there can violate the property.
  private boolean allowsNoRoute(Location location, Invariant invariant) {
    CareSet care = careSets == null ? null : careSets.get(location);
    if (care == null) {
      return invariant.isFalse();
    }
    return !care.isEmpty() && !invariant.getBDD().andSat(care._care);
  }

  /// The conjunction of the given requirement with what is already required at the location: the
  /// invariant inferred there if any, otherwise the enforced assumption there if any, otherwise
  /// true. Consumes neither.
  private Invariant strengthen(Location location, Invariant requirement) {
    Invariant existing = inferred.get(location);
    if (existing == null) {
      existing = enforcedAssumptions.get(location);
    }
    return existing == null ? requirement.copy() : strongestCommonImplicant(existing, requirement);
  }

  /// Records the invariant inferred at the location, freeing the one it replaces. Only invariants
  /// in the inferred map belong to this object; enforced assumptions belong to the network, which
  /// later inference runs reuse, so they are never freed here. Returns true if the location had no
  /// inferred invariant before or it differed from the new one.
  private boolean setInferred(Location location, Invariant invariant) {
    Invariant replaced = inferred.put(location, invariant);
    if (replaced == null) {
      return true;
    }
    boolean changed = !replaced.equals(invariant);
    replaced.free();
    return changed;
  }

  /// Performs iterative invariant inference using the weakest preconditions
  private Optional<CounterExample> inferenceLoop(boolean pushFalse) {
    while (!working.isEmpty()) {
      Location location = working.remove();
      assert inferred.containsKey(location)
          : "Trying to get existing invariant for unvisited location: " + location;
      Invariant property = inferred.get(location);
      // assert !property.isFalse();
      if (location instanceof Edge edge && edge.hasSrcNode()) {
        Node src = edge.getSrcNode();
        assert src != null;
        if (this.checksFalseAssumption(src)) {
          // inferred can be false because false implies anything
          setInferred(src, Invariant.getFalse(this.tbdd));
        } else {
          RoutingPolicy exportPolicy = exports.get(edge);
          // the requirement on the route the export policy produces, then on the route before it,
          // then on the route at the sender before its pre-export processing, which also drops the
          // routes it would not reflect
          Invariant sent =
              new Invariant(tbdd, sentProtocolStep(edge).pre(property.getBDDCopy()));
          Invariant wp = this.getWeakestPrecondition(sent, exportPolicy);
          sent.free();
          wp = new Invariant(tbdd, sendStep(edge).pre(wp.getBDD()));
          Invariant strengthened = strengthen(src, wp);
          Invariant updated = relaxByPreference(src, strengthened);
          if (updated != strengthened) {
            strengthened.free();
          }
          // restrict again: strengthen may have conjoined an enforced assumption, which belongs to
          // the network and is not restricted, and the excuses ORed in since the weakest
          // precondition do not have the rest of the prefix constraint (see PrefixRestriction).
          // Every stored invariant must be in restricted form, so that the check for a change
          // compares them exactly.
          updated = restricted(freeOutsideCare(src, updated));
          wp.free();
          boolean changed = setInferred(src, updated);
          // a node will never be a checked assumption
          if (!pushFalse && allowsNoRoute(src, updated)) {
            return Optional.of(new CounterExample(src, property, location));
          } else if (changed && !working.contains(src)) {
            working.add(src);
          }
        }
      } else if (location instanceof Node node) {
        for (Edge edge : node.getAllIncomingEdges()) {
          if (this.checksFalseAssumption(edge)) {
            // inferred can be false because false implies anything
            setInferred(edge, Invariant.getFalse(this.tbdd));
          } else {
            RoutingPolicy importPolicy = imports.get(edge);
            Invariant wp = this.getWeakestPrecondition(property, importPolicy);
            // the requirement on the route the receiver gets, before its import processing (which
            // also drops the routes loop prevention catches), then on the route as the sender's
            // export policy produced it, before BGP's own export transformations
            BDD received = receiveStep(edge).pre(wp.getBDD());
            wp = new Invariant(tbdd, RouteStep.preAll(postExportSteps(edge), received));
            // restrict again: strengthen may have conjoined an enforced assumption, which belongs
            // to the network and is not restricted, and the excuses ORed in since the weakest
            // precondition do not have the rest of the prefix constraint (see PrefixRestriction).
            // Every stored invariant must be in restricted form, so that the check for a change
            // compares them exactly.
            Invariant updated = restricted(freeOutsideCare(edge, strengthen(edge, wp)));
            wp.free();
            boolean changed = setInferred(edge, updated);
            // if we inferred false, but the edge is incoming then this isn't necessarily a
            // counterexample - rather a condition which should be checked if it holds
            if (!pushFalse
                && allowsNoRoute(edge, updated)
                && !checkedAssumptions.containsKey(edge)) {
              return Optional.of(new CounterExample(edge, property, location));
            } else if (allowsNoRoute(edge, updated) && checkedAssumptions.containsKey(edge)) {
              // don't push false back past a checked assumption: verificationAssumptionCheck
              // reports whether the assumption implies it. Under a prefix restriction, false
              // means false for the prefixes of interest, and with care sets, false on the care
              // set.
            } else if (changed && !working.contains(edge)) {
              working.add(edge);
            }
          }
        }
      }
    }
    return Optional.empty(); // success - no counterexample
  }

  /// Checks if verification succeed by checking assumptions.
  /// If it fails (i.e. the assumption does not imply the needed invariant), we find a route example
  /// which is a counterexample that adheres to the assumption but does not satisfy the invariant
  private Map<Location, Bgpv4Route> verificationAssumptionCheck() {
    Map<Location, Bgpv4Route> checks = new HashMap<>();
    for (Location location : checkedAssumptions.keySet()) {
      // fix to make sure that we only consider well-formed assumptions
      Invariant wellFormedAssumption =
          new Invariant(
              tbdd,
              checkedAssumptions
                  .get(location)
                  .getBDDCopy()
                  .andWith(tbdd.getOriginalRoute().wellFormednessConstraints(true)));
      Invariant infer = inferred.getOrDefault(location, Invariant.getFalse(tbdd));
      if (!wellFormedAssumption.implies(infer)) {
        BDD constraint =
            wellFormedAssumption
                .getBDDCopy()
                .andWith(infer.getBDD().not())
                .andWith(tbdd.getOriginalRoute().wellFormednessConstraints(true));
        assert !constraint.isZero();
        checks.put(location, getRouteExample(tbdd, constraint));
        constraint.free();
      }
      wellFormedAssumption.free();
    }
    return checks;
  }

  /**
   * Based on configured values, runs verification by inferring invariants in order to verify
   * whatever target properties and locations are provided. Included for violation analysis to avoid
   * logging every inference query in the loop.
   *
   * @param pushFalse indicates whether to continue pushing a false invariant backward or to stop
   *     and signal an error. stopping early is sound and can provide better error localization, but
   *     it can also yield a false positive if no routes can actually reach that location.
   * @return Result indicating if verification succeeded, what the inferred invariants are and a
   *     counterexample if applicable
   */
  public Result run(boolean pushFalse) {
    inferred.clear();
    working.clear();
    if (careSetsWanted && loopPrevention) {
      if (careSets != null) {
        Set<CareSet> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
        distinct.addAll(careSets.values());
        distinct.forEach(CareSet::free);
      }
      LOGGER.info("Computing care sets for inference.");
      Map<Location, BDD> sets =
          LoopStateCareSets.compute(bgpSteps, nodes, edges, checkedAssumptions, imports, exports);
      // many locations have the same care set, which is split once
      Map<BDD, CareSet> split = new HashMap<>();
      careSets = new HashMap<>();
      sets.forEach(
          (location, care) -> {
            CareSet existing = split.get(care);
            if (existing == null) {
              existing = new CareSet(care);
              split.put(care, existing);
            } else {
              care.free();
            }
            careSets.put(location, existing);
          });
      LOGGER.info(
          "Care sets: {} locations, {} distinct care sets.", careSets.size(), split.size());
    }
    LOGGER.info("Initializing invariants for inference.");
    initializeInvariants(); // adds to working list
    LOGGER.info("Beginning initial inference of safety invariants.");
    Optional<CounterExample> counter = inferenceLoop(pushFalse);
    LOGGER.info("Inference loop terminated.");
    Map<Location, Bgpv4Route> checks = verificationAssumptionCheck();

    // TODO - this can only be re-enabled if the Lightyear checks also account for the
    // export transformations that the preImport function handles during our analysis
    // Lightyear style check to only run during testing
    /*
    assert counter.isPresent()
            || (new Lightyear(this.imports, this.exports)).check(inferred).isEmpty()
        : "Checks that all invariants are sufficient as preconditions to imply the following postcondition";
     */

    Set<Location> allowingNoRoute = new HashSet<>();
    inferred.forEach(
        (location, invariant) -> {
          if (allowsNoRoute(location, invariant)) {
            allowingNoRoute.add(location);
          }
        });
    return new Result(
        counter.isEmpty() && checks.isEmpty(), inferred, counter, checks, allowingNoRoute);
  }

  /**
   * Based on configured values, runs verification by inferring invariants in order to verify
   * whatever target properties and locations are provided.
   *
   * @return Result indicating if verification succeeded, what the inferred invariants are and a
   *     counterexample if applicable
   */
  public Result run() {
    return this.run(false);
  }

  /// Get the inferred invariants -- not a copy
  public Map<Location, Invariant> getInferred() {
    return this.inferred;
  }

  private BDD prefixSpaceToBDD(PrefixSpace space) {
    BDDRoute r = new BDDRoute(tbdd.getFactory(), tbdd.getConfigAtomicPredicates());
    BDDFactory factory = r.getPrefix().getFactory();
    BDD result = factory.zero();
    for (PrefixRange range : space.getPrefixRanges()) {
      result.orWith(isRelevantForDestination(r, range));
    }
    return result;
  }

  /// Restricts inference to routes for the given prefixes: conjoins them into the checked
  /// assumptions, and represents every invariant only on routes for them (see PrefixRestriction).
  /// Routing never changes a route's prefix, and the checked assumptions only allow these
  /// prefixes, so every check gives the same answer as without the restriction. The one difference
  /// is in what is reported: a requirement that is false for these prefixes at an edge with a
  /// checked assumption is not pushed back past it (see inferenceLoop), so a failure there does not
  /// also show up upstream.
  public void restrictToPrefix(PrefixSpace space) {
    BDD prefixes = prefixSpaceToBDD(space);
    for (Location location : checkedAssumptions.keySet()) {
      BDD existing = checkedAssumptions.get(location).getBDDCopy();
      existing.andWith(prefixes.id());
      checkedAssumptions.put(location, new Invariant(tbdd, existing));
    }
    if (prefixRestriction != null) {
      prefixRestriction.free();
    }
    prefixRestriction = prefixes.isZero() ? null : new PrefixRestriction(prefixes);
    prefixes.free();
    // policy paths cached before the restriction are not restricted
    computedPathsCache.clear();
  }

  /// The restriction of every invariant to routes for the prefixes of interest. The prefixes are
  /// split into a cube, the literals on prefix and prefix-length variables that they fix, and the
  /// rest of the constraint (for example a range of lengths, or nothing for a single prefix). A BDD
  /// is restricted by substituting the cube's values for its variables, which removes them, and
  /// conjoining the rest.
  ///
  /// The restriction agrees with the BDD on routes for the prefixes, and depends only on its value
  /// there, so two invariants that agree on those routes have the same restriction. That keeps the
  /// fixpoint's check for a change exact.
  private static final class PrefixRestriction {
    private final BDD _cube;
    private final BDD _rest;

    PrefixRestriction(BDD prefixes) {
      _cube = ImpliedLiterals.of(prefixes);
      _rest = prefixes.restrict(_cube);
    }

    /// The restriction of the BDD; does not consume it
    BDD apply(BDD bdd) {
      BDD restricted = bdd.restrict(_cube);
      return _rest.isOne() ? restricted : restricted.andWith(_rest.id());
    }

    /// The restriction of the invariant; consumes it
    Invariant apply(TransferBDD tbdd, Invariant invariant) {
      Invariant restricted = new Invariant(tbdd, apply(invariant.getBDD()));
      invariant.free();
      return restricted;
    }

    void free() {
      _cube.free();
      _rest.free();
    }
  }

  /// A care set (see useCareSets), split like PrefixRestriction into the literals it implies and
  /// the rest. An invariant I is stored as I with the implied literals' values substituted, ORed
  /// with the complement of the rest:
  ///
  /// - It agrees with I on the care set, since every route there has those values.
  /// - It depends only on I's values on the care set, which keeps the fixpoint's check for a change
  ///   exact.
  /// - It does not mention the implied literals' variables at all, and the complement it is ORed
  ///   with is that of the smaller residual care set.
  private static final class CareSet {
    /// the whole care set
    private final BDD _care;
    /// the literals it implies (one if none)
    private final BDD _implied;
    /// the complement of the rest: the care set with those literals substituted
    private final BDD _notRest;

    /// Takes ownership of the care set. A false care set (no route reaches the location) implies
    /// no literals here, so its residual is false and every invariant becomes true.
    CareSet(BDD care) {
      _care = care;
      _implied = care.isZero() ? care.getFactory().one() : ImpliedLiterals.of(care);
      BDD rest = care.restrict(_implied);
      _notRest = rest.not();
      rest.free();
    }

    boolean isEverything() {
      return _care.isOne();
    }

    boolean isEmpty() {
      return _care.isZero();
    }

    /// The invariant, free outside the care set; does not consume it
    BDD freeOutside(BDD invariant) {
      BDD substituted = _implied.isOne() ? invariant.id() : invariant.restrict(_implied);
      return _notRest.isZero() ? substituted : substituted.orWith(_notRest.id());
    }

    void free() {
      _care.free();
      _implied.free();
      _notRest.free();
    }
  }

  /// The invariant restricted to the prefixes of interest, if any; consumes it
  private Invariant restricted(Invariant invariant) {
    return prefixRestriction == null ? invariant : prefixRestriction.apply(tbdd, invariant);
  }

  /// The policy's paths with their input constraints restricted to the prefixes of interest,
  /// leaving out those that no route for them takes. Caches the result where weakestPrecondition
  /// looks for it.
  private void cacheRestrictedPaths(RoutingPolicy policy) {
    Tuple<String, RoutingPolicy> key = Invariant.pathsCacheKey(policy);
    if (computedPathsCache.containsKey(key)) {
      return;
    }
    List<TransferReturn> restricted = new ArrayList<>();
    for (TransferReturn path : Invariant.computePaths(tbdd, policy)) {
      BDD inputConstraints = prefixRestriction.apply(path.getInputConstraints());
      if (inputConstraints.isZero()) {
        inputConstraints.free();
      } else {
        restricted.add(new TransferReturn(path.getOutputRoute(), inputConstraints, path.getAccepted()));
      }
    }
    computedPathsCache.put(key, restricted);
  }
}
