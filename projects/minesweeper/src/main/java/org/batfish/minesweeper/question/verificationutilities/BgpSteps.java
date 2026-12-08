package org.batfish.minesweeper.question.verificationutilities;

import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;
import org.batfish.common.bdd.MutableBDDInteger;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.BgpTopologyUtils.ConfedSessionType;
import org.batfish.minesweeper.bdd.BDDRoute;
import org.batfish.minesweeper.bdd.TransferBDD;
import org.batfish.minesweeper.question.verificationutilities.RouteStep.Case;

/// The steps of BGP's own processing of a route as it crosses a session, as in Batfish
/// (BgpProtocolHelper), described as RouteSteps so that invariant inference (backward, with pre)
/// and the analysis of what can reach each location (forward, with post) share one model. In the
/// order a route takes them over an edge:
///
/// 1. At the sender, before its export policy: send.
/// 2. The sender's export policy (not modeled here), then sentProtocol.
/// 3. BGP's transformations after the export policy: postExport.
/// 4. At the receiver, before its import policy: receive.
/// 5. The receiver's import policy (not modeled here).
///
/// Every method returns new steps, which the caller must free.
public final class BgpSteps {
  private final @Nonnull BDDFactory _factory;
  private final @Nonnull BDDRoute _route;
  private final boolean _loopPrevention;

  public BgpSteps(@Nonnull TransferBDD tbdd) {
    this(tbdd, true);
  }

  /// With loopPrevention false, the receiver drops no route for its AS path, cluster list or
  /// originator ID (see receive). Leaving those drops out only means more routes reach a location,
  /// so an analysis stays sound, but it may report violations that loop prevention rules out.
  public BgpSteps(@Nonnull TransferBDD tbdd, boolean loopPrevention) {
    _factory = tbdd.getFactory();
    _route = tbdd.getOriginalRoute();
    _loopPrevention = loopPrevention;
  }

  /// The sender's processing of a route before its export policy, for routes sent over the edge:
  ///
  /// - A route learned over iBGP goes to another iBGP peer only if the sender reflects it, as in
  ///   Batfish (BgpProtocolHelper.isReflectable): a route reflector reflects a route learned from
  ///   one of its clients to its non-clients, and to its other clients if client-to-client
  ///   reflection is on; it reflects a route learned from a non-client to its clients only. A
  ///   router that is not a reflector has no clients, so it relays no iBGP route. Other routes
  ///   are dropped. (Applies only to edges known to be iBGP, with a sender in the network.)
  /// - The updates to the state that route reflection uses (transformBgpRoutePreExport): a route
  ///   the sender learned over iBGP and sends over iBGP keeps its originator ID, and its cluster
  ///   list gains the cluster ID the sender uses on the session, if any; any other route gets the
  ///   sender's router ID as its originator ID and an empty cluster list.
  ///
  /// The protocol here is the one the route had at the sender. If the session's type is unknown,
  /// either update may happen.
  public @Nonnull RouteStep send(@Nonnull Edge edge) {
    RoutingProtocol protocol = edge.sessionProtocol();
    Node sender = edge.getSrcNode();
    BDD dropped = _factory.zero();
    if (protocol == RoutingProtocol.IBGP && sender != null) {
      BDD fromClient = _route.getReceivedFromRrClient();
      BDD notReflected;
      if (edge.senderTreatsDstAsClient()) {
        notReflected = sender.clientToClientReflection() ? _factory.zero() : fromClient.id();
      } else {
        notReflected = fromClient.not();
      }
      dropped = _route.getProtocolHistory().value(RoutingProtocol.IBGP).andWith(notReflected);
    }
    List<Case> cases = new ArrayList<>();
    if (protocol == RoutingProtocol.BGP) {
      cases.add(injected(edge, _factory.one()));
    } else {
      BDD learnedOverIbgp = _route.getProtocolHistory().value(RoutingProtocol.IBGP);
      Long clusterId = edge.senderClusterId();
      BDD inClusterList = clusterId == null ? null : _route.getClusterListContains(clusterId);
      cases.add(
          new Case(
              learnedOverIbgp.id(),
              inClusterList == null ? _factory.one() : inClusterList.id(),
              _factory.one()));
      cases.add(injected(edge, learnedOverIbgp.not()));
      learnedOverIbgp.free();
      if (protocol == null) {
        cases.add(injected(edge, _factory.one()));
      }
    }
    return new RouteStep(_factory, dropped, cases);
  }

  /// The case of a route the sender injects into the session (rather than reflects): its
  /// originator ID becomes the sender's router ID (unknown if the sender's is not known) and its
  /// cluster list is cleared. Takes ownership of the guard.
  private Case injected(Edge edge, BDD guard) {
    List<BDD> values = new ArrayList<>();
    for (BDD contains : _route.getClusterListContains()) {
      values.add(contains.not());
    }
    Node sender = edge.getSrcNode();
    Ip senderId = sender == null ? null : sender.getRouterId();
    BDD unknown = _factory.one();
    if (senderId != null) {
      values.add(_route.originatorValue(senderId));
    } else {
      unknown = _route.getOriginator().support();
    }
    return new Case(guard, _factory.andAllAndFree(values), unknown);
  }

  /// The sender's pre-export processing gives a route the protocol of the session. The sender's
  /// export policy still sees the protocol the route had at the sender, as in Batfish, so this step
  /// comes after the export policy. If the session's type is unknown, it may be either.
  public @Nonnull RouteStep sentProtocol(@Nonnull Edge edge) {
    return new RouteStep(_factory, _factory.zero(), protocolCases(edge.sessionProtocol(), null));
  }

  /// One case per protocol the session may have, setting the route's protocol to it, and if a
  /// session to a receiver is given, recording whether the route came from one of its
  /// route-reflector clients
  private List<Case> protocolCases(@Nullable RoutingProtocol protocol, @Nullable Edge receiving) {
    List<RoutingProtocol> protocols =
        protocol == null ? List.of(RoutingProtocol.IBGP, RoutingProtocol.BGP) : List.of(protocol);
    List<Case> cases = new ArrayList<>();
    for (RoutingProtocol p : protocols) {
      BDD values = _route.getProtocolHistory().value(p);
      if (receiving != null) {
        boolean fromClient = p == RoutingProtocol.IBGP && receiving.dstTreatsSrcAsClient();
        BDD client = _route.getReceivedFromRrClient();
        values.andWith(fromClient ? client.id() : client.not());
      }
      cases.add(Case.assigning(values));
    }
    return cases;
  }

  /// BGP's transformations of a route after the export policy runs, as in Batfish
  /// (BgpProtocolHelper.transformBgpRoutePostExport), in order:
  ///
  /// - The weight is reset to 0.
  /// - On eBGP, the local preference is reset to 100, except within a confederation, where it is
  ///   kept.
  /// - On eBGP, the sender adds its AS for the session to the AS path. Within a confederation it is
  ///   added as a confederation segment, which does not count toward the path's length. Otherwise
  ///   it is added as an ordinary segment, which adds one to the length, after the confederation
  ///   segments are removed if the session crosses a confederation's border. A sender that replaces
  ///   the ASes in the path (Batfish's replaceNonLocalAsesOnExport) then turns every segment into
  ///   an ordinary one with its own AS; within a confederation the resulting length depends on the
  ///   number of confederation segments, which is not tracked, so it is treated as unknown.
  ///
  /// An iBGP session across a confederation's border, with a router whose AS is the
  /// confederation's AS number, changes none of this, so the confederation segments are kept, as
  /// in Batfish.
  ///
  /// With attributes false, only the AS path's loop-prevention state is updated, leaving the
  /// weight, local preference and AS-path length alone (for the forward analysis of that state).
  public @Nonnull List<RouteStep> postExport(@Nonnull Edge edge, boolean attributes) {
    List<BDD> values = new ArrayList<>();
    if (attributes) {
      values.add(_route.getWeight().value(0L));
    }
    BDD unknown = _factory.one();
    boolean shiftLength = false;
    if (edge.isEBGP()) {
      ConfedSessionType confedType = edge.confedSessionType();
      boolean withinConfed = confedType == ConfedSessionType.WITHIN_CONFED;
      boolean replaces = edge.senderReplacesAses();
      if (attributes && !withinConfed) {
        values.add(_route.getLocalPref().value(100L));
      }
      values.addAll(sentAsValues(edge, confedType, replaces));
      if (attributes) {
        if (!withinConfed) {
          shiftLength = true;
        } else if (replaces) {
          unknown = _route.getAsPathLength().support();
        }
      }
    }
    List<RouteStep> steps = new ArrayList<>();
    steps.add(
        new RouteStep(
            _factory,
            _factory.zero(),
            List.of(new Case(_factory.one(), _factory.andAllAndFree(values), unknown))));
    if (shiftLength) {
      steps.add(asPathLengthIncrement());
    }
    return steps;
  }

  /// The values that an eBGP export over the edge gives the tracked AS-path state, as fresh
  /// literals: the sender's AS is added, within a confederation as a confederation segment; and
  /// the confederation segments are removed when crossing a confederation's border, as are all
  /// segments when the sender replaces the ASes in the path (leaving only its own AS).
  private List<BDD> sentAsValues(Edge edge, ConfedSessionType confedType, boolean replaces) {
    boolean withinConfed = confedType == ConfedSessionType.WITHIN_CONFED;
    Long senderAs = edge.senderAs();
    BDD added =
        senderAs == null
            ? null
            : withinConfed && !replaces
                ? _route.getAsPathContainsConfed(senderAs)
                : _route.getAsPathContains(senderAs);
    List<BDD> values = new ArrayList<>();
    if (added != null) {
      values.add(added.id());
    }
    if (replaces) {
      for (BDD contains : _route.getAsPathContains()) {
        if (!contains.equals(added)) {
          values.add(contains.not());
        }
      }
    }
    if (replaces || confedType == ConfedSessionType.ACROSS_CONFED_BORDER) {
      for (BDD contains : _route.getAsPathContainsConfed()) {
        if (!contains.equals(added)) {
          values.add(contains.not());
        }
      }
    }
    return values;
  }

  /// The AS-path length grows by one when the sender prepends its AS on an eBGP export.
  ///
  /// The length is modeled as a fixed-width integer, so the increment saturates at the maximum
  /// representable length rather than overflowing. Unlike the clipping used for local preference,
  /// this is not a router behaviour -- an AS path is just a count -- it is a widening that makes the
  /// fixed-width field sound: the top value means "that many or more". Saturation therefore makes
  /// the increment non-injective, so going backward it is a relation rather than a decrement,
  /// since a route received at the top length may have been sent at either of the top two
  /// lengths.
  ///
  /// TODO: nothing reports when a length actually saturates. Constraints written by the user are
  /// rejected at the maximum (see Invariant.ClauseBuilder), but a length computed by the analysis
  /// can still reach the ceiling, after which every result about it is really a statement about
  /// "15 or more". That is sound, but it is silent: a good path may be reported whose real AS path
  /// is longer than the one shown. Either surface a warning when a computed length saturates, or
  /// widen the field far enough that real networks cannot reach it.
  private RouteStep asPathLengthIncrement() {
    MutableBDDInteger length = _route.getAsPathLength();
    // derived from the field width so that this stays correct if BDDRoute ever widens the field
    long maxLength = (1L << length.size()) - 1;
    List<Case> cases = new ArrayList<>();
    for (long sent = 0; sent <= maxLength; sent++) {
      cases.add(
          new Case(
              length.value(sent), length.value(Math.min(sent + 1, maxLength)), _factory.one()));
    }
    return new RouteStep(_factory, _factory.zero(), cases);
  }

  /// The receiver's processing of a route before its import policy:
  ///
  /// - Routes that BGP's loop prevention drops: a route whose AS path contains the receiver's AS
  ///   for the session, unless the session allows it (allowas-in). As in Batfish, the check looks
  ///   at every segment of the AS path, including confederation segments: within a confederation
  ///   the receiver's AS for the session is its member AS, which other members add as a
  ///   confederation segment. On iBGP, also a route whose originator ID is the receiver's router
  ///   ID, or whose cluster list contains one of the receiver's cluster IDs. Batfish performs these
  ///   checks before sending the route, but they are on the attributes of the route as sent, so as
  ///   RFC 4456 says, they are made here at the receiver. The two differ in one case, which is not
  ///   modeled: Batfish compares the originator ID before the sender sets it to its own router ID
  ///   (for a route it injects into iBGP), so a sender with the receiver's router ID does not have
  ///   its routes dropped.
  /// - The state BGP records for the route: the protocol of the session, and whether the route came
  ///   from one of the receiver's route-reflector clients. If the session's type is unknown, it may
  ///   be either.
  ///
  /// Without loop prevention (see the constructor), only the second applies.
  ///
  /// The loop-prevention state is known only as far as the model updates it (see
  /// BDDRoute.getAsPathContains): routes entering the network can have any values for it, so an
  /// incoming route is dropped whenever that state says so, whatever an assumption on its AS-path
  /// regexes says.
  public @Nonnull RouteStep receive(@Nonnull Edge edge) {
    BDD dropped = _factory.zero();
    if (!_loopPrevention) {
      return new RouteStep(_factory, dropped, protocolCases(edge.sessionProtocol(), edge));
    }
    Long receiverAs = edge.getDstAs();
    if (receiverAs != null && !edge.dstAllowsLocalAsIn()) {
      BDD contains = _route.getAsPathContains(receiverAs);
      if (contains != null) {
        dropped.orWith(contains.id());
      }
      BDD containsConfed = _route.getAsPathContainsConfed(receiverAs);
      if (containsConfed != null) {
        dropped.orWith(containsConfed.id());
      }
    }
    Node receiver = edge.getDstNode();
    if (edge.sessionProtocol() == RoutingProtocol.IBGP && receiver != null) {
      for (long clusterId : receiver.getClusterIds()) {
        BDD contains = _route.getClusterListContains(clusterId);
        if (contains != null) {
          dropped.orWith(contains.id());
        }
      }
      Ip routerId = receiver.getRouterId();
      Node sender = edge.getSrcNode();
      if (routerId != null && (sender == null || !routerId.equals(sender.getRouterId()))) {
        BDD isReceiver = _route.originatorIs(routerId);
        if (isReceiver != null) {
          dropped.orWith(isReceiver);
        }
      }
    }
    return new RouteStep(_factory, dropped, protocolCases(edge.sessionProtocol(), edge));
  }

  /// For the forward analysis only: a routing policy may prepend the given ASes to a route's AS
  /// path, so the route's "AS path contains" bit for each of them may become true (one step per AS,
  /// since a policy may prepend any subset of them). If the policy may also prepend ASes that
  /// cannot be determined, any tracked AS may be added.
  public @Nonnull List<RouteStep> mayPrepend(@Nonnull Collection<Long> ases, boolean undetermined) {
    List<RouteStep> steps = new ArrayList<>();
    if (undetermined) {
      for (BDD contains : _route.getAsPathContains()) {
        steps.add(mayBecomeTrue(contains));
      }
    } else {
      for (long as : ases) {
        BDD contains = _route.getAsPathContains(as);
        if (contains != null) {
          steps.add(mayBecomeTrue(contains));
        }
      }
    }
    return steps;
  }

  private RouteStep mayBecomeTrue(BDD variable) {
    return new RouteStep(
        _factory,
        _factory.zero(),
        List.of(
            new Case(_factory.one(), _factory.one(), _factory.one()),
            Case.assigning(variable.id())));
  }

  /// The variables of the state that loop prevention and route reflection use, together with the
  /// protocol: everything that decides, apart from routing policies, whether BGP passes a route
  /// on. A conjunction of the variables.
  public @Nonnull BDD loopStateVars() {
    BDD vars = _factory.one();
    for (BDD v : _route.getAsPathContains()) {
      vars.andWith(v.id());
    }
    for (BDD v : _route.getAsPathContainsConfed()) {
      vars.andWith(v.id());
    }
    vars.andWith(_route.getReceivedFromRrClient().id());
    for (BDD v : _route.getClusterListContains()) {
      vars.andWith(v.id());
    }
    vars.andWith(_route.getOriginator().support());
    vars.andWith(_route.getProtocolHistory().support());
    return vars;
  }

  public static void freeAll(@Nonnull List<RouteStep> steps) {
    steps.forEach(RouteStep::free);
  }
}
