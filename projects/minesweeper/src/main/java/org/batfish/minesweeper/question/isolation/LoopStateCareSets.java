package org.batfish.minesweeper.question.isolation;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Queue;
import java.util.Set;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.AsExpr;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.minesweeper.question.reachability.PrependedAsCollector;
import org.batfish.minesweeper.question.verificationutilities.BgpSteps;
import org.batfish.minesweeper.question.verificationutilities.Edge;
import org.batfish.minesweeper.question.verificationutilities.Invariant;
import org.batfish.minesweeper.question.verificationutilities.Location;
import org.batfish.minesweeper.question.verificationutilities.Node;
import org.batfish.minesweeper.question.verificationutilities.RouteStep;
import org.batfish.minesweeper.utils.Tuple;

/// Care sets for invariant inference: for each location, an over-approximation of the values that
/// routes there can have for the state that BGP's loop prevention and route reflection use, and
/// for the protocol (BgpSteps.loopStateVars). Every other part of a route is left free.
///
/// The sets are computed forward from the checked assumptions, through BGP's own processing of
/// routes over each session (the same BgpSteps that inference uses backward) and the ASes that
/// routing policies may prepend, to a fixpoint. Everything else that routing policies do is
/// ignored: a route that a policy would drop still counts as reaching the next location, which
/// only makes the sets larger.
///
/// Invariant inference only needs each invariant to be right on the routes that can reach its
/// location (see Infer.useCareSets), so outside these sets it is free.
final class LoopStateCareSets {
  private final @Nonnull BgpSteps steps;
  private final @Nonnull Map<Edge, RoutingPolicy> imports;
  private final @Nonnull Map<Edge, RoutingPolicy> exports;
  private final @Nonnull Map<Location, BDD> care = new HashMap<>();
  private final @Nonnull Queue<Location> working = new ArrayDeque<>();
  private final @Nonnull Set<Location> queued = new HashSet<>();
  private final @Nonnull Map<RoutingPolicy, Set<AsExpr>> prependedByPolicy = new HashMap<>();

  private LoopStateCareSets(
      BgpSteps steps, Map<Edge, RoutingPolicy> imports, Map<Edge, RoutingPolicy> exports) {
    this.steps = steps;
    this.imports = imports;
    this.exports = exports;
  }

  /// The care set at each location the analysis covers: every node, each node's sessions in both
  /// directions, the given edges and the sources. It is false at a covered location that no route
  /// can reach. A location missing from the result was not analyzed, so nothing is known about the
  /// routes there. The sources are the checked assumptions; nodes and edges are the network's.
  static @Nonnull Map<Location, BDD> compute(
      @Nonnull BgpSteps steps,
      @Nonnull Map<String, Node> nodes,
      @Nonnull Collection<Edge> edges,
      @Nonnull Map<Location, Invariant> sources,
      @Nonnull Map<Edge, RoutingPolicy> imports,
      @Nonnull Map<Edge, RoutingPolicy> exports) {
    return new LoopStateCareSets(steps, imports, exports).run(nodes, edges, sources);
  }

  private Map<Location, BDD> run(
      Map<String, Node> nodes, Collection<Edge> edges, Map<Location, Invariant> sources) {
    // the edges each node sends routes over: the network's edges may include only one direction of
    // a session, and may leave out the sessions to neighbors outside the network, so each node's
    // sessions are added in both directions
    Set<Edge> allEdges = new LinkedHashSet<>(edges);
    nodes
        .values()
        .forEach(
            n -> {
              allEdges.addAll(n.getAllIncomingEdges());
              allEdges.addAll(n.getAllOutgoingEdges());
            });
    Map<String, List<Edge>> outgoing = new HashMap<>();
    for (Edge edge : allEdges) {
      Node sender = edge.getSrcNode();
      if (sender != null) {
        outgoing.computeIfAbsent(sender.getName(), k -> new ArrayList<>()).add(edge);
      }
    }

    Map<Edge, RouteStep> send = new HashMap<>();
    Map<Edge, RouteStep> sentProtocol = new HashMap<>();
    Map<Edge, List<RouteStep>> postExport = new HashMap<>();
    Map<Edge, RouteStep> receive = new HashMap<>();
    BDD vars = steps.loopStateVars();
    BDDFactory factory = vars.getFactory();
    sources.forEach((location, assumption) -> join(location, assumption.getBDD().project(vars)));
    vars.free();

    while (!working.isEmpty()) {
      Location location = working.remove();
      queued.remove(location);
      BDD here = care.get(location);
      if (location instanceof Edge edge) {
        Node receiver = edge.getDstNode();
        if (receiver == null) {
          continue;
        }
        BDD routes =
            RouteStep.postAll(
                postExport.computeIfAbsent(edge, e -> steps.postExport(e, false)), here.id());
        routes = receive.computeIfAbsent(edge, steps::receive).post(routes);
        routes = prepends(imports.get(edge), routes);
        join(receiver, routes);
      } else if (location instanceof Node node) {
        for (Edge edge : outgoing.getOrDefault(node.getName(), List.of())) {
          BDD routes = send.computeIfAbsent(edge, steps::send).post(here.id());
          routes = prepends(exports.get(edge), routes);
          routes = sentProtocol.computeIfAbsent(edge, steps::sentProtocol).post(routes);
          join(edge, routes);
        }
      }
    }
    send.values().forEach(RouteStep::free);
    sentProtocol.values().forEach(RouteStep::free);
    postExport.values().forEach(BgpSteps::freeAll);
    receive.values().forEach(RouteStep::free);

    // the covered locations that no route reaches
    Set<Location> covered = new HashSet<>(nodes.values());
    covered.addAll(allEdges);
    covered.addAll(sources.keySet());
    covered.forEach(location -> care.computeIfAbsent(location, l -> factory.zero()));
    return care;
  }

  /// Adds the routes to the care set at the location, and queues it if that grows the set.
  /// Consumes the routes.
  private void join(Location location, BDD routes) {
    if (routes.isZero()) {
      routes.free();
      return;
    }
    BDD existing = care.get(location);
    if (existing == null) {
      care.put(location, routes);
    } else {
      BDD joined = existing.or(routes);
      routes.free();
      if (joined.equals(existing)) {
        joined.free();
        return;
      }
      existing.free();
      care.put(location, joined);
    }
    if (queued.add(location)) {
      working.add(location);
    }
  }

  /// The routes after the policy, as far as the ASes it may prepend are concerned: each "AS path
  /// contains" bit for an AS it may prepend may become true. Consumes the routes.
  private BDD prepends(@Nullable RoutingPolicy policy, BDD routes) {
    if (policy == null) {
      return routes;
    }
    Set<AsExpr> prepended =
        prependedByPolicy.computeIfAbsent(
            policy,
            p ->
                new PrependedAsCollector()
                    .visitAll(p.getStatements(), new Tuple<>(new HashSet<>(), p.getOwner())));
    if (prepended.isEmpty()) {
      return routes;
    }
    // the symbolic route analysis only handles literal ASes (TransferBDD.prependASPath); any other
    // expression may add any AS, as far as this analysis can tell
    List<Long> ases = new ArrayList<>();
    boolean undetermined = false;
    for (AsExpr expr : prepended) {
      if (expr instanceof ExplicitAs explicit) {
        ases.add(explicit.getAs());
      } else {
        undetermined = true;
      }
    }
    List<RouteStep> mayPrepend = steps.mayPrepend(ases, undetermined);
    BDD result = RouteStep.postAll(mayPrepend, routes);
    BgpSteps.freeAll(mayPrepend);
    return result;
  }
}
