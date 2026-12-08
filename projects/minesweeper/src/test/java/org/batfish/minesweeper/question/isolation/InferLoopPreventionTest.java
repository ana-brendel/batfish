package org.batfish.minesweeper.question.isolation;

import static org.batfish.datamodel.LineAction.PERMIT;
import static org.batfish.minesweeper.question.verificationutilities.Setup.getConfigAtomicPredicates;
import static org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.addToCommunities;
import static org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.clearCommunities;
import static org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.includeCommunities;
import static org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.permitRoute;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableSortedMap;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Function;
import net.sf.javabdd.BDD;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.AddressFamilyCapabilities;
import org.batfish.datamodel.bgp.BgpConfederation;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.bgp.LocalOriginationTypeTieBreaker;
import org.batfish.datamodel.bgp.NextHopIpTieBreaker;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.datamodel.routing_policy.expr.LiteralAsList;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.PrependAsPath;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.minesweeper.BgpLoopTracking;
import org.batfish.minesweeper.bdd.BDDRoute;
import org.batfish.minesweeper.bdd.TransferBDD;
import org.batfish.minesweeper.question.searchroutepolicies.RegexConstraint;
import org.batfish.minesweeper.question.searchroutepolicies.RegexConstraints;
import org.batfish.minesweeper.question.verificationutilities.BgpSteps;
import org.batfish.minesweeper.question.verificationutilities.Edge;
import org.batfish.minesweeper.question.verificationutilities.Invariant;
import org.batfish.minesweeper.question.verificationutilities.Location;
import org.batfish.minesweeper.question.verificationutilities.NetworkInfo;
import org.batfish.minesweeper.question.verificationutilities.Node;
import org.batfish.minesweeper.question.verificationutilities.RouteStep;
import org.batfish.minesweeper.question.verificationutilities.Setup;
import org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.Networkv2;
import org.batfish.minesweeper.question.verificationutilities.TestConfigConstructionUtils.NodeRecord;
import org.junit.Before;
import org.junit.Test;

/// Tests that invariant inference takes BGP's loop prevention into account: a route that BGP drops
/// on its way to a router need not satisfy that router's invariant. The rules are AS-path loop
/// detection, iBGP relaying with route reflection, the originator ID, and cluster lists. It also
/// tests the protocol that BGP records for a route, which the iBGP rules depend on and which
/// policies can match.
///
/// Each test checks a property of the form "no route at x carries 2:2". The external neighbors'
/// imports clear all communities, so a route with 2:2 can only reach x after some policy tags it,
/// which is an export unless the test says otherwise.
public class InferLoopPreventionTest {
  private static final String PERMIT_ALL = "permitAll";
  private static final String CLEAR = "clearCommunities";
  private static final String TAG = "tag";
  private static final String TAG_AND_PREPEND = "tagAndPrepend";
  private static final String COMM = "2:2";
  private static final String PREFIX = "2.4.8.0/24";
  private static final PrefixSpace PREFIX_SPACE =
      new PrefixSpace(PrefixRange.fromString(PREFIX));

  private final NetworkFactory nf = new NetworkFactory();
  private Map<NodeRecord, Configuration> configs;
  private Map<NodeRecord, Long> ases;
  private Map<NodeRecord, Map<Ip, PeerSpec>> neighbors;
  private Map<NodeRecord, Long> clusterIds;
  private Map<NodeRecord, Set<NodeRecord>> clients;
  private Map<NodeRecord, Set<Ip>> outsideClients;
  private Set<NodeRecord> noClientToClient;
  private Map<NodeRecord, Long> confederations;
  private RoutingPolicy template;
  private int nextRouter;

  @Before
  public void setup() {
    configs = new LinkedHashMap<>();
    ases = new HashMap<>();
    neighbors = new HashMap<>();
    clusterIds = new HashMap<>();
    clients = new HashMap<>();
    outsideClients = new HashMap<>();
    noClientToClient = new HashSet<>();
    confederations = new HashMap<>();
    nextRouter = 1;
  }

  /// A configured neighbor: its AS, the import and export policies for it, whether the receiver
  /// accepts routes containing its own AS from it, and whether the sender replaces the ASes in
  /// the paths it sends it
  private record PeerSpec(
      long remoteAs,
      String importPolicy,
      String exportPolicy,
      boolean allowLocalAsIn,
      boolean replaceAses) {
    PeerSpec withExport(String policy) {
      return new PeerSpec(remoteAs, importPolicy, policy, allowLocalAsIn, replaceAses);
    }

    PeerSpec withImport(String policy) {
      return new PeerSpec(remoteAs, policy, exportPolicy, allowLocalAsIn, replaceAses);
    }

    PeerSpec allowingLocalAsIn() {
      return new PeerSpec(remoteAs, importPolicy, exportPolicy, true, replaceAses);
    }

    PeerSpec replacingAses() {
      return new PeerSpec(remoteAs, importPolicy, exportPolicy, allowLocalAsIn, true);
    }
  }

  private NodeRecord router(String name, long as) {
    NodeRecord node = new NodeRecord("10.0.0." + nextRouter++, name);
    Configuration config =
        nf.configurationBuilder()
            .setHostname(name)
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .setDefaultInboundAction(PERMIT)
            .build();
    includeCommunities(config, "^" + COMM + "$");
    template =
        nf.routingPolicyBuilder()
            .setOwner(config)
            .setName(PERMIT_ALL)
            .setStatements(permitRoute(true))
            .build();
    policy(config, CLEAR, clearCommunities());
    policy(config, TAG, addToCommunities(COMM));
    List<Statement> tagAndPrepend = new ArrayList<>();
    // the prepended AS is the one of the first router, a
    tagAndPrepend.add(new PrependAsPath(new LiteralAsList(List.of(new ExplicitAs(1L)))));
    tagAndPrepend.addAll(addToCommunities(COMM));
    policy(config, TAG_AND_PREPEND, tagAndPrepend);
    configs.put(node, config);
    ases.put(node, as);
    neighbors.put(node, new HashMap<>());
    return node;
  }

  private void policy(Configuration owner, String name, List<Statement> statements) {
    nf.routingPolicyBuilder().setOwner(owner).setName(name).setStatements(statements).build();
  }

  /// A session between a and b that permits everything; iBGP if they are in the same AS
  private void session(NodeRecord a, NodeRecord b) {
    neighbors.get(a).put(b.getIp(), permitAll(ases.get(b)));
    neighbors.get(b).put(a.getIp(), permitAll(ases.get(a)));
  }

  private static PeerSpec permitAll(long remoteAs) {
    return new PeerSpec(remoteAs, PERMIT_ALL, PERMIT_ALL, false, false);
  }

  /// A session from an external neighbor into node, whose import clears all communities
  private void external(NodeRecord node, String ip, long externalAs) {
    neighbors
        .get(node)
        .put(Ip.parse(ip), new PeerSpec(externalAs, CLEAR, PERMIT_ALL, false, false));
  }

  /// Makes the router a route reflector that uses the given cluster ID on all its sessions
  private void reflector(NodeRecord router, long clusterId) {
    clusterIds.put(router, clusterId);
  }

  /// Makes the client a route-reflector client of the reflector
  private void client(NodeRecord reflector, NodeRecord client) {
    clients.computeIfAbsent(reflector, k -> new HashSet<>()).add(client);
  }

  /// Makes the external neighbor at the given IP, outside the network, a route-reflector client of
  /// the reflector
  private void outsideClient(NodeRecord reflector, String ip) {
    outsideClients.computeIfAbsent(reflector, k -> new HashSet<>()).add(Ip.parse(ip));
  }

  /// Turns off reflection between the router's route-reflector clients
  private void noClientToClient(NodeRecord router) {
    noClientToClient.add(router);
  }

  /// Puts the routers in a confederation with the given AS number; each router's AS is its member
  /// AS. Like FRR, each router lists only its own member AS as a member.
  private void confederation(long confederationAs, NodeRecord... routers) {
    for (NodeRecord router : routers) {
      confederations.put(router, confederationAs);
    }
  }

  /// The AS that node's neighbor uses on their session: the neighbor's confederation AS number if
  /// node is outside that confederation, and the neighbor's own AS otherwise
  private long remoteAs(NodeRecord node, NodeRecord neighbor) {
    Long confederation = confederations.get(neighbor);
    if (confederation != null && !confederation.equals(confederations.get(node))) {
      return confederation;
    }
    return ases.get(neighbor);
  }

  /// Defines a policy on the node that sets the local preference of every route and permits it;
  /// returns its name
  private String setLocalPreference(NodeRecord node, long localPreference) {
    String name = "setLocalPreference" + localPreference;
    policy(
        configs.get(node),
        name,
        List.of(
            new SetLocalPreference(new LiteralLong(localPreference)),
            new Statements.StaticStatement(Statements.ExitAccept)));
    return name;
  }

  /// Sets the policy that sender exports to receiver with
  private void export(NodeRecord sender, NodeRecord receiver, String policy) {
    neighbors.get(sender).compute(receiver.getIp(), (ip, spec) -> spec.withExport(policy));
  }

  /// Sets the policy that receiver imports with from the neighbor at the given IP
  private void importFrom(NodeRecord receiver, Ip neighbor, String policy) {
    neighbors.get(receiver).compute(neighbor, (ip, spec) -> spec.withImport(policy));
  }

  /// Defines a policy on the node that tags exactly the routes of the given protocols and permits
  /// every route, after clearing all communities if clearFirst is true; returns its name
  private String tagProtocols(NodeRecord node, boolean clearFirst, RoutingProtocol... protocols) {
    String name = "tag" + Arrays.toString(protocols) + (clearFirst ? "AfterClear" : "");
    List<Statement> statements = new ArrayList<>();
    if (clearFirst) {
      statements.addAll(clearCommunities().subList(0, 1));
    }
    statements.add(
        new If(new MatchProtocol(protocols), addToCommunities(COMM), permitRoute(true)));
    policy(configs.get(node), name, statements);
    return name;
  }

  private Networkv2 build() {
    Map<Ip, NodeRecord> routerByIp = new HashMap<>();
    configs.keySet().forEach(node -> routerByIp.put(node.getIp(), node));
    for (NodeRecord node : configs.keySet()) {
      Vrf vrf =
          nf.vrfBuilder()
              .setOwner(configs.get(node))
              .setName(Configuration.DEFAULT_VRF_NAME)
              .build();
      Map<Ip, BgpActivePeerConfig> peers = new HashMap<>();
      neighbors
          .get(node)
          .forEach(
              (ip, spec) ->
                  peers.put(
                      ip,
                      BgpActivePeerConfig.builder()
                          .setLocalAs(ases.get(node))
                          .setRemoteAs(
                              routerByIp.containsKey(ip)
                                  ? remoteAs(node, routerByIp.get(ip))
                                  : spec.remoteAs())
                          .setConfederation(confederations.get(node))
                          .setReplaceNonLocalAsesOnExport(spec.replaceAses())
                          .setClusterId(clusterIds.get(node))
                          .setIpv4UnicastAddressFamily(
                              Ipv4UnicastAddressFamily.builder()
                                  .setAddressFamilyCapabilities(
                                      AddressFamilyCapabilities.builder()
                                          .setAllowLocalAsIn(spec.allowLocalAsIn())
                                          .build())
                                  .setRouteReflectorClient(
                                      routerByIp.containsKey(ip)
                                          ? clients
                                              .getOrDefault(node, Set.of())
                                              .contains(routerByIp.get(ip))
                                          : outsideClients.getOrDefault(node, Set.of()).contains(ip))
                                  .setImportPolicy(spec.importPolicy())
                                  .setExportPolicy(spec.exportPolicy())
                                  .build())
                          .build()));
      BgpConfederation confederation =
          confederations.containsKey(node)
              ? new BgpConfederation(confederations.get(node), Set.of(ases.get(node)))
              : null;
      nf.bgpProcessBuilder()
          .setConfederation(confederation)
          .setRouterId(node.getIp())
          .setEbgpAdminCost(0)
          .setIbgpAdminCost(0)
          .setLocalAdminCost(0)
          .setLocalOriginationTypeTieBreaker(LocalOriginationTypeTieBreaker.NO_PREFERENCE)
          .setNetworkNextHopIpTieBreaker(NextHopIpTieBreaker.HIGHEST_NEXT_HOP_IP)
          .setRedistributeNextHopIpTieBreaker(NextHopIpTieBreaker.HIGHEST_NEXT_HOP_IP)
          .setClientToClientReflection(!noClientToClient.contains(node))
          .setVrf(vrf)
          .build()
          .setNeighbors(ImmutableSortedMap.copyOf(peers));
    }
    TransferBDD tbdd =
        new TransferBDD(
            getConfigAtomicPredicates(
                Set.of(RegexConstraint.parse(COMM)), Set.of(), configs.values()));
    return new Networkv2(tbdd, configs, template, List.of());
  }

  /// Whether inference verifies that no route at node carries 2:2
  private boolean noTagAt(Networkv2 net, NodeRecord node) {
    return holdsAt(
        net,
        node,
        Invariant.clauseBuilder()
            .setCommunities(new RegexConstraints(List.of(RegexConstraint.parse("!" + COMM))))
            .build(net.tbdd(), net.template()));
  }

  /// Whether inference verifies that every route at node satisfies the given property
  private boolean holdsAt(Networkv2 net, NodeRecord node, BDD property) {
    return holdsAt(net, node, property, true);
  }

  /// Whether inference verifies that every route at node satisfies the given property, modeling
  /// BGP's loop prevention only if loopPrevention is true (see Infer.withoutLoopPrevention)
  private boolean holdsAt(Networkv2 net, NodeRecord node, BDD property, boolean loopPrevention) {
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    Infer infer = info.toInfer();
    if (!loopPrevention) {
      infer.withoutLoopPrevention();
    }
    infer.addProperty(node.instantiate(info), new Invariant(net.tbdd(), property));
    return infer.run().verified;
  }

  /// The property that no route carries 2:2
  private static BDD noTag(Networkv2 net) {
    return Invariant.clauseBuilder()
        .setCommunities(new RegexConstraints(List.of(RegexConstraint.parse("!" + COMM))))
        .build(net.tbdd(), net.template());
  }

  /// Whether inference verifies that no route at node has the given local preference
  private boolean noLocalPreferenceAt(Networkv2 net, NodeRecord node, long localPreference) {
    return holdsAt(
        net, node, net.tbdd().getOriginalRoute().getLocalPref().value(localPreference).not());
  }

  /// Whether inference verifies that no route at node has an AS path of the given length
  private boolean noAsPathLengthAt(Networkv2 net, NodeRecord node, long length) {
    return holdsAt(net, node, net.tbdd().getOriginalRoute().getAsPathLength().value(length).not());
  }

  @Test
  public void loopedRouteIsExcused() {
    // b's routes all come from a, so the routes b tags on its export back to a carry a's AS
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(b, a, TAG);
    assertTrue(noTagAt(build(), a));
  }

  @Test
  public void loopedRouteIsNotExcusedWithoutLoopPrevention() {
    // as in loopedRouteIsExcused, but a's AS-path loop check is left out, so the tagged routes b
    // sends back to a count
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(b, a, TAG);
    Networkv2 net = build();
    assertFalse(holdsAt(net, a, noTag(net), false));
  }

  @Test
  public void routeFromElsewhereIsNotExcused() {
    // b also has routes from its own external neighbor, which do not carry a's AS
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    external(b, "100.0.0.2", 200);
    session(a, b);
    export(b, a, TAG);
    assertFalse(noTagAt(build(), a));
  }

  @Test
  public void loopThroughTwoAsesIsExcused() {
    // a, b, and c form a ring; every route at c has passed through a
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    NodeRecord c = router("c", 3);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    session(c, a);
    export(c, a, TAG);
    export(b, a, TAG);
    assertTrue(noTagAt(build(), a));
  }

  @Test
  public void prependOfReceiverAsIsExcused() {
    // b's routes come from its own external neighbor, but b's export to a prepends a's AS
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    external(b, "100.0.0.2", 200);
    session(a, b);
    export(b, a, TAG_AND_PREPEND);
    assertTrue(noTagAt(build(), a));
  }

  @Test
  public void allowAsInDisablesExcuse() {
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(b, a, TAG);
    neighbors.get(a).compute(b.getIp(), (ip, spec) -> spec.allowingLocalAsIn());
    assertFalse(noTagAt(build(), a));
  }

  @Test
  public void replacedAsesDisableExcuse() {
    // b replaces the ASes in the paths it sends a with its own, so a no longer sees its AS
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(b, a, TAG);
    neighbors.get(b).compute(a.getIp(), (ip, spec) -> spec.replacingAses());
    assertFalse(noTagAt(build(), a));
  }

  // iBGP relaying and route reflection. In each test a, b, and c share AS 1, a has an external
  // neighbor, and b tags the routes it exports to c; the property is checked at c.

  @Test
  public void ibgpRouteIsNotRelayed() {
    // b is not a route reflector, so it does not pass the route it learned from a over iBGP to c
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    assertTrue(noTagAt(build(), c));
  }

  @Test
  public void ibgpRelayingIsModeledWithoutLoopPrevention() {
    // as in ibgpRouteIsNotRelayed: that b passes no iBGP route on is part of BGP's relaying rules,
    // not of loop prevention, so it holds either way
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    Networkv2 net = build();
    assertTrue(holdsAt(net, c, noTag(net), false));
  }

  @Test
  public void ebgpRouteIsPassedOverIbgp() {
    // control: b also has its own external neighbor, and passes its routes to c
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    external(b, "100.0.0.2", 200);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    assertFalse(noTagAt(build(), c));
  }

  @Test
  public void noReflectionFromNonClientToNonClient() {
    // b reflects routes for its client d, but neither a nor c is a client
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    NodeRecord d = router("d", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    session(b, d);
    export(b, c, TAG);
    reflector(b, 1);
    client(b, d);
    assertTrue(noTagAt(build(), c));
  }

  @Test
  public void reflectionFromClientToNonClient() {
    // control: a is a client of b, so b reflects a's route to c
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    reflector(b, 1);
    client(b, a);
    assertFalse(noTagAt(build(), c));
  }

  @Test
  public void reflectionBetweenClients() {
    // control: a and c are clients of b, which reflects between clients
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    reflector(b, 1);
    client(b, a);
    client(b, c);
    assertFalse(noTagAt(build(), c));
  }

  @Test
  public void noReflectionBetweenClientsWithoutClientToClient() {
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, TAG);
    reflector(b, 1);
    client(b, a);
    client(b, c);
    noClientToClient(b);
    assertTrue(noTagAt(build(), c));
  }

  @Test
  public void reflectorDoesNotReturnRouteToOriginator() {
    // a is rr's only client and only source of routes; rr does not reflect a's route back to a,
    // which is its originator
    NodeRecord a = router("a", 1);
    NodeRecord rr = router("rr", 1);
    external(a, "100.0.0.1", 100);
    session(a, rr);
    export(rr, a, TAG);
    reflector(rr, 1);
    client(rr, a);
    assertTrue(noTagAt(build(), a));
  }

  @Test
  public void reflectorReturnsOtherClientsRoutes() {
    // control: rr's other client c has its own external neighbor, and rr reflects c's routes to a
    NodeRecord a = router("a", 1);
    NodeRecord rr = router("rr", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    external(c, "100.0.0.2", 200);
    session(a, rr);
    session(rr, c);
    export(rr, a, TAG);
    reflector(rr, 1);
    client(rr, a);
    client(rr, c);
    assertFalse(noTagAt(build(), a));
  }

  @Test
  public void reflectorsInOneClusterDropEachOthersReflections() {
    // rr1 reflects its client a's route to rr2, adding their shared cluster ID, so rr2 drops it
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    external(a, "100.0.0.1", 100);
    session(a, rr1);
    session(rr1, rr2);
    export(rr1, rr2, TAG);
    reflector(rr1, 1);
    reflector(rr2, 1);
    client(rr1, a);
    assertTrue(noTagAt(build(), rr2));
  }

  @Test
  public void reflectorsInOneClusterAcceptEachOthersReflectionsWithoutLoopPrevention() {
    // as in reflectorsInOneClusterDropEachOthersReflections, but rr2's cluster-list check is left
    // out
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    external(a, "100.0.0.1", 100);
    session(a, rr1);
    session(rr1, rr2);
    export(rr1, rr2, TAG);
    reflector(rr1, 1);
    reflector(rr2, 1);
    client(rr1, a);
    Networkv2 net = build();
    assertFalse(holdsAt(net, rr2, noTag(net), false));
  }

  @Test
  public void noCareSetsWithoutLoopPrevention() {
    // care sets describe only the state loop prevention uses, so none are computed without it
    NodeRecord a = router("a", 1);
    NodeRecord rr = router("rr", 1);
    external(a, "100.0.0.1", 100);
    session(a, rr);
    reflector(rr, 1);
    client(rr, a);
    Networkv2 net = build();
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    Infer infer = info.toInfer();
    infer.useCareSets();
    infer.withoutLoopPrevention();
    infer.addProperty(rr.instantiate(info), new Invariant(net.tbdd(), noTag(net)));
    infer.run();
    assertTrue(infer.getCareSets().isEmpty());
  }

  @Test
  public void noLoopStateIsTrackedOnRequest() {
    // with loop prevention left out, symbolic routes need none of its state
    NodeRecord a = router("a", 1);
    NodeRecord rr = router("rr", 2);
    external(a, "100.0.0.1", 100);
    session(a, rr);
    reflector(rr, 1);
    client(rr, a);
    build();
    Map<Configuration, Collection<RoutingPolicy>> policies = new HashMap<>();
    configs.values().forEach(c -> policies.put(c, c.getRoutingPolicies().values()));
    assertEquals(
        BgpLoopTracking.NONE,
        getConfigAtomicPredicates(Set.of(RegexConstraint.parse(COMM)), Set.of(), policies, false)
            .getLoopTracking());
    assertFalse(
        getConfigAtomicPredicates(Set.of(RegexConstraint.parse(COMM)), Set.of(), policies, true)
            .getLoopTracking()
            .ases()
            .isEmpty());
  }

  @Test
  public void displayedInvariantLeavesOutLoopExcuses() {
    // a's invariant "no 2:2, or the AS path contains AS 1" excuses routes a's loop check drops; the
    // table shows the requirement on every route whatever its loop state, rather than projecting
    // the loop state away existentially, which would show no requirement at all
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    Networkv2 net = build();
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    BDD excused = noTag(net).orWith(net.tbdd().getOriginalRoute().getAsPathContains(1L).id());
    Location location = a.instantiate(info);
    IsolationResult result =
        new IsolationResult(
            info,
            false,
            Map.of(),
            Map.of(),
            Map.of(location, new Invariant(net.tbdd(), excused)),
            Set.of(),
            Optional.empty());
    List<String> shown =
        result.getAnswerElementAll("").getRowsList().stream()
            .filter(row -> row.getString(Setup.LOCATION_RELEVANCE_COL).equals("Internal Location"))
            .map(row -> row.getString(Setup.INFERRED_INVARIANTS_COL))
            .toList();
    assertEquals(List.of("!comm(2:2)"), shown);
  }

  @Test
  public void reflectorsInDifferentClustersAcceptEachOthersReflections() {
    // control: rr2 is in a different cluster, so it accepts the route rr1 reflects
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    external(a, "100.0.0.1", 100);
    session(a, rr1);
    session(rr1, rr2);
    export(rr1, rr2, TAG);
    reflector(rr1, 1);
    reflector(rr2, 2);
    client(rr1, a);
    assertFalse(noTagAt(build(), rr2));
  }

  // The protocol BGP records for a route, which policies can match. As in Batfish, an import
  // policy sees the protocol of the session the route arrives on (BGP for eBGP, IBGP for iBGP),
  // and an export policy sees the protocol of the session the sender learned the route on, not of
  // the one it sends it on. In each test, one policy tags the routes of some protocols.

  @Test
  public void ebgpImportSeesBgp() {
    // a's import from its external neighbor tags iBGP routes, but routes arrive over eBGP
    NodeRecord a = router("a", 1);
    external(a, "100.0.0.1", 100);
    importFrom(a, Ip.parse("100.0.0.1"), tagProtocols(a, true, RoutingProtocol.IBGP));
    assertTrue(noTagAt(build(), a));
  }

  @Test
  public void ebgpImportOfBgpIsTagged() {
    // control: the import tags eBGP routes
    NodeRecord a = router("a", 1);
    external(a, "100.0.0.1", 100);
    importFrom(a, Ip.parse("100.0.0.1"), tagProtocols(a, true, RoutingProtocol.BGP));
    assertFalse(noTagAt(build(), a));
  }

  @Test
  public void ibgpImportSeesIbgp() {
    // b's import from a tags eBGP routes, but routes arrive from a over iBGP
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    importFrom(b, a.getIp(), tagProtocols(b, false, RoutingProtocol.BGP));
    assertTrue(noTagAt(build(), b));
  }

  @Test
  public void ibgpImportOfIbgpIsTagged() {
    // control: b's import tags iBGP routes
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    importFrom(b, a.getIp(), tagProtocols(b, false, RoutingProtocol.IBGP));
    assertFalse(noTagAt(build(), b));
  }

  @Test
  public void exportSeesProtocolRouteWasLearnedWith() {
    // a's export to b over iBGP tags iBGP routes, but a learned its routes over eBGP
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(a, b, tagProtocols(a, false, RoutingProtocol.IBGP));
    assertTrue(noTagAt(build(), b));
  }

  @Test
  public void exportOfEbgpLearnedRouteIsTagged() {
    // control: a's export to b tags eBGP routes
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(a, b, tagProtocols(a, false, RoutingProtocol.BGP));
    assertFalse(noTagAt(build(), b));
  }

  @Test
  public void ebgpExportSeesIbgpLearnedRoute() {
    // b's export to c over eBGP tags eBGP routes, but b learns from a over iBGP; the routes c sends
    // back to b carry b's AS, so b drops them
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, tagProtocols(b, false, RoutingProtocol.BGP));
    assertTrue(noTagAt(build(), c));
  }

  @Test
  public void ebgpExportOfIbgpLearnedRouteIsTagged() {
    // control: b's export to c tags iBGP routes
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    NodeRecord c = router("c", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    session(b, c);
    export(b, c, tagProtocols(b, false, RoutingProtocol.IBGP));
    assertFalse(noTagAt(build(), c));
  }

  @Test
  public void exportTermForLocalRoutesDoesNotMatchLearnedRoutes() {
    // a's export to b tags aggregate and static routes; inference only covers routes that enter
    // the network over an edge, which a learns over BGP, so the term never matches
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 2);
    external(a, "100.0.0.1", 100);
    session(a, b);
    export(a, b, tagProtocols(a, false, RoutingProtocol.AGGREGATE, RoutingProtocol.STATIC));
    assertTrue(noTagAt(build(), b));
  }

  // Confederations. In each test, confederation 100 has members 65001 (c1) and 65002 (c2), and c1
  // has an external neighbor. As in Batfish, a router sending over eBGP within the confederation
  // adds its member AS as a confederation segment of the AS path, which does not count toward the
  // path's length, and keeps the local preference; one sending across the border removes the
  // confederation segments and adds the confederation's AS number. A receiver's loop check looks
  // for the AS it uses on the session in every segment.

  @Test
  public void memberAsLoopIsExcused() {
    // c2's routes all come from c1, so they carry c1's member AS
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, c2);
    export(c2, c1, TAG);
    assertTrue(noTagAt(build(), c1));
  }

  @Test
  public void confederationAsLoopIsExcused() {
    // the route leaves the confederation at c1 and comes back in at c2, which checks the
    // confederation's AS number on its session with x
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    NodeRecord x = router("x", 2);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, x);
    session(x, c2);
    export(x, c2, TAG);
    assertTrue(noTagAt(build(), c2));
  }

  @Test
  public void memberAsIsRemovedAtBorder() {
    // c2 removes the member ASes when sending to f, outside the confederation, so f accepts the
    // route although f is also in AS 65001
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    NodeRecord f = router("f", 65001);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, c2);
    session(c2, f);
    export(c2, f, TAG);
    assertFalse(noTagAt(build(), f));
  }

  @Test
  public void localPreferenceIsKeptWithinConfederation() {
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, c2);
    export(c1, c2, setLocalPreference(c1, 200));
    assertFalse(noLocalPreferenceAt(build(), c2, 200));
  }

  @Test
  public void localPreferenceIsResetAcrossBorder() {
    // control: x is outside the confederation, so it sees the default local preference
    NodeRecord c1 = router("c1", 65001);
    NodeRecord x = router("x", 2);
    confederation(100, c1);
    external(c1, "100.0.0.1", 1000);
    session(c1, x);
    export(c1, x, setLocalPreference(c1, 200));
    assertTrue(noLocalPreferenceAt(build(), x, 200));
  }

  @Test
  public void asPathLengthIsUnchangedWithinConfederation() {
    // c1's external neighbor can send a route with an empty AS path, which has length 1 at c1, and
    // c1's member AS does not add to it
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, c2);
    assertFalse(noAsPathLengthAt(build(), c2, 1));
  }

  @Test
  public void asPathLengthGrowsAcrossBorder() {
    // control: c1 adds the confederation's AS number when sending to x
    NodeRecord c1 = router("c1", 65001);
    NodeRecord x = router("x", 2);
    confederation(100, c1);
    external(c1, "100.0.0.1", 1000);
    session(c1, x);
    assertTrue(noAsPathLengthAt(build(), x, 1));
  }

  // Which loop-prevention state is tracked. A cluster ID is added to a route only by a router that
  // reflects it, which needs a route-reflector client, and the originator ID only matters if some
  // route is reflected. State that nothing in the model sets cannot change a verdict, so it is not
  // tracked.

  @Test
  public void onlyReflectorsClusterIdsAreTracked() {
    // rr1 has a client; rr2 has a cluster ID but no clients, so it never adds it
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    session(a, rr1);
    session(rr1, rr2);
    reflector(rr1, 1);
    reflector(rr2, 2);
    client(rr1, a);
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(1L), tracking.clusterIds());
    assertEquals(3, tracking.routerIds().size());
  }

  @Test
  public void clusterIdsOfReflectorsWithOnlyOutsideClientsAreNotTracked() {
    // rr's only client is outside the network, so a route rr reflects with its cluster ID either
    // leaves the network or reaches a, which neither uses that cluster ID nor passes the route on
    // over iBGP; and no route comes back over iBGP to the router that injected it
    NodeRecord a = router("a", 1);
    NodeRecord rr = router("rr", 1);
    session(a, rr);
    external(rr, "100.0.0.1", 1);
    reflector(rr, 1);
    outsideClient(rr, "100.0.0.1");
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(), tracking.clusterIds());
    assertEquals(List.of(), tracking.routerIds());
  }

  @Test
  public void reflectionStateIsTrackedPerIbgpGroup() {
    // AS 1 reflects within the network (a is rr1's client); AS 2's reflector rr2 serves only an
    // outside client. eBGP resets the cluster list and originator, so only AS 1's state is tracked.
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord b = router("b", 2);
    NodeRecord rr2 = router("rr2", 2);
    session(a, rr1);
    session(b, rr2);
    session(rr1, rr2);
    external(rr2, "100.0.0.2", 2);
    reflector(rr1, 1);
    reflector(rr2, 2);
    client(rr1, a);
    outsideClient(rr2, "100.0.0.2");
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(1L), tracking.clusterIds());
    assertEquals(Set.of(a.getIp(), rr1.getIp()), Set.copyOf(tracking.routerIds()));
  }

  @Test
  public void clusterIdsSharedAcrossAsesAreNotTracked() {
    // rr1 and rr2 use the same cluster ID but are in different ASes, and eBGP clears the cluster
    // list, so neither ever sees a route the other tagged
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 2);
    session(rr1, rr2);
    external(rr1, "100.0.0.1", 1);
    external(rr2, "100.0.0.2", 2);
    reflector(rr1, 7);
    reflector(rr2, 7);
    outsideClient(rr1, "100.0.0.1");
    outsideClient(rr2, "100.0.0.2");
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(), tracking.clusterIds());
    assertEquals(List.of(), tracking.routerIds());
  }

  @Test
  public void everyReflectorsClusterIdsAreTrackedWithReflectionInTheNetwork() {
    // rr1 has a client in the network, so routes can be reflected around the network and come back
    // to any reflector, including rr2, whose only client is outside
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    session(a, rr1);
    session(rr1, rr2);
    external(rr2, "100.0.0.2", 1);
    reflector(rr1, 1);
    reflector(rr2, 2);
    client(rr1, a);
    outsideClient(rr2, "100.0.0.2");
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(1L, 2L), tracking.clusterIds());
  }

  @Test
  public void sharedClusterIdsOfReflectorsWithOnlyOutsideClientsAreTracked() {
    // rr1 and rr2 share cluster ID 7, so rr2 drops the routes rr1 reflects to it; rr3's cluster ID
    // is its own
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    NodeRecord rr3 = router("rr3", 1);
    session(rr1, rr2);
    session(rr1, rr3);
    session(rr2, rr3);
    external(rr1, "100.0.0.1", 1);
    external(rr2, "100.0.0.2", 1);
    external(rr3, "100.0.0.3", 1);
    reflector(rr1, 7);
    reflector(rr2, 7);
    reflector(rr3, 9);
    outsideClient(rr1, "100.0.0.1");
    outsideClient(rr2, "100.0.0.2");
    outsideClient(rr3, "100.0.0.3");
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(7L), tracking.clusterIds());
  }

  @Test
  public void peerSharingTheClusterIdDropsReflectedRoutes() {
    // r reflects its outside client's routes to r2, tagging them on export; r2 uses r's cluster ID,
    // so it drops them, as Batfish does
    NodeRecord r = router("r", 1);
    NodeRecord r2 = router("r2", 1);
    session(r, r2);
    external(r, "100.0.0.1", 1);
    reflector(r, 7);
    reflector(r2, 7);
    outsideClient(r, "100.0.0.1");
    export(r, r2, TAG);
    assertTrue(noTagAt(build(), r2));
  }

  @Test
  public void peerWithAnotherClusterIdAcceptsReflectedRoutes() {
    // control: with its own cluster ID, r2 accepts the tagged routes
    NodeRecord r = router("r", 1);
    NodeRecord r2 = router("r2", 1);
    session(r, r2);
    external(r, "100.0.0.1", 1);
    reflector(r, 7);
    reflector(r2, 8);
    outsideClient(r, "100.0.0.1");
    export(r, r2, TAG);
    assertFalse(noTagAt(build(), r2));
  }

  @Test
  public void nothingForReflectionIsTrackedWithoutReflectors() {
    // b has a cluster ID but no clients, so no route is ever reflected
    NodeRecord a = router("a", 1);
    NodeRecord b = router("b", 1);
    session(a, b);
    reflector(b, 1);
    BgpLoopTracking tracking = build().tbdd().getConfigAtomicPredicates().getLoopTracking();
    assertEquals(List.of(), tracking.clusterIds());
    assertEquals(List.of(), tracking.routerIds());
  }
  // Care sets (Infer.useCareSets). Inference with care sets must infer, at each location, an
  // invariant that agrees on the care set there with the one it infers without them, and give the
  // same verdict. The networks below have route reflection, confederations and prepends, so that
  // the care sets actually restrict the loop-prevention state.

  /// Runs inference for "no route at node carries 2:2" (as the interference check runs it) with
  /// and without care sets, and checks that they agree on every location's care set
  private void checkCareSetsAgree(Networkv2 net, NodeRecord node) {
    checkCareSetsAgree(net, info -> Set.of(node.instantiate(info)));
  }

  private void checkCareSetsAgree(
      Networkv2 net, Function<NetworkInfo, Set<Location>> targets) {
    BDD property =
        Invariant.clauseBuilder()
            .setCommunities(new RegexConstraints(List.of(RegexConstraint.parse("!" + COMM))))
            .build(net.tbdd(), net.template());
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    Infer plain = info.toInfer();
    targets.apply(info).forEach(t -> plain.addProperty(t, new Invariant(net.tbdd(), property.id())));
    Infer.Result plainResult = plain.run(true);
    Infer cared = info.toInfer();
    targets.apply(info).forEach(t -> cared.addProperty(t, new Invariant(net.tbdd(), property.id())));
    cared.useCareSets();
    Infer.Result caredResult = cared.run(true);
    Map<Location, BDD> care = cared.getCareSets();

    for (Location target : targets.apply(info)) {
      assertTrue("care set at " + target, care.containsKey(target));
      assertFalse("routes reach " + target, care.get(target).isZero());
    }
    assertEquals(plainResult.verified, caredResult.verified);
    assertEquals(plainResult.checks.keySet(), caredResult.checks.keySet());
    boolean restricts = false;
    for (Map.Entry<Location, Invariant> entry : plainResult.invariants.entrySet()) {
      Location location = entry.getKey();
      BDD careHere = care.get(location);
      Invariant withCare = caredResult.invariants.get(location);
      assertNotNull("care set at " + location, careHere);
      if (careHere.isZero()) {
        // no route reaches the location, so its invariant is free
        assertTrue(withCare == null || withCare.isTrue());
        continue;
      }
      restricts |= !careHere.isOne();
      assertEquals(
          "invariant at " + location,
          entry.getValue().getBDD().and(careHere),
          withCare.getBDD().and(careHere));
      // the variables the care set fixes are substituted away
      BDD implied = ImpliedLiterals.of(careHere);
      if (!implied.isOne()) {
        assertFalse(
            "invariant at " + location + " mentions a fixed variable",
            withCare.getBDD().testsVars(implied.support()));
      }
    }
    // otherwise the comparison above proves nothing
    assertTrue("some care set restricts the routes", restricts);
  }

  /// Two clusters, each with a client that has an external neighbor
  private Networkv2 twoClusters() {
    NodeRecord a = router("a", 1);
    NodeRecord rr1 = router("rr1", 1);
    NodeRecord rr2 = router("rr2", 1);
    NodeRecord c = router("c", 1);
    external(a, "100.0.0.1", 100);
    external(c, "100.0.0.2", 200);
    session(a, rr1);
    session(rr1, rr2);
    session(rr2, c);
    export(rr1, rr2, TAG);
    reflector(rr1, 1);
    reflector(rr2, 2);
    client(rr1, a);
    client(rr2, c);
    return build();
  }

  /// The router of the network being built with the given name
  private NodeRecord routerNamed(String name) {
    return configs.keySet().stream().filter(n -> n.name().equals(name)).findFirst().orElseThrow();
  }

  @Test
  public void careSetsAgreeWithRouteReflection() {
    Networkv2 net = twoClusters();
    checkCareSetsAgree(net, routerNamed("c"));
  }

  /// A target on the edges that leave the network, as in a check that no route leaves with a
  /// community
  @Test
  public void careSetsAgreeOnEdgesLeavingTheNetwork() {
    Networkv2 net = twoClusters();
    checkCareSetsAgree(net, NetworkInfo::allEdgesLeavingNetwork);
  }

  /// The network's edges may leave out the sessions to neighbors outside the network (as for a
  /// snapshot of full configurations), but routes still leave over them, so they get care sets
  @Test
  public void careSetsCoverEdgesLeavingTheNetwork() {
    Networkv2 net = twoClusters();
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    Map<String, Node> nodes = new HashMap<>();
    Set<Edge> intoRouters = new HashSet<>();
    for (NodeRecord record : configs.keySet()) {
      Node node = record.instantiate(info);
      nodes.put(node.getName(), node);
      intoRouters.addAll(node.getAllIncomingEdges());
    }
    Set<Location> leaving = info.allEdgesLeavingNetwork();
    assertFalse(leaving.isEmpty());
    assertTrue(leaving.stream().noneMatch(intoRouters::contains));
    BgpSteps steps = new BgpSteps(net.tbdd());
    Map<Location, BDD> care =
        LoopStateCareSets.compute(
            steps, nodes, intoRouters, info.getCheckedAssumptions(), Map.of(), Map.of());
    for (Location edge : leaving) {
      assertTrue("care set at " + edge, care.containsKey(edge));
      assertFalse("routes leave over " + edge, care.get(edge).isZero());
    }
    care.values().forEach(BDD::free);
  }

  @Test
  public void careSetsAgreeWithConfederationsAndPrepends() {
    NodeRecord c1 = router("c1", 65001);
    NodeRecord c2 = router("c2", 65002);
    NodeRecord d = router("d", 2);
    confederation(100, c1, c2);
    external(c1, "100.0.0.1", 1000);
    session(c1, c2);
    session(c2, d);
    session(d, c1);
    export(c2, d, TAG_AND_PREPEND);
    checkCareSetsAgree(build(), c1);
  }

  /// Each of BGP's steps (BgpSteps) is one relation, read backward by pre and forward by post, so
  /// for every constraint q: post(pre(q)) implies q, and q implies pre(post(q))
  @Test
  public void bgpStepsPreAndPostAreDual() {
    Networkv2 net = twoClusters();
    NetworkInfo info = net.getInfo(PREFIX_SPACE);
    BDDRoute route = net.tbdd().getOriginalRoute();
    BDD ibgp = route.getProtocolHistory().value(RoutingProtocol.IBGP);
    BDD clusterOne = route.getClusterListContains(1L);
    List<BDD> constraints =
        List.of(
            clusterOne.or(ibgp.and(route.getReceivedFromRrClient().not())),
            route.getAsPathContains()[0].not().andWith(route.getAsPathLength().value(3)),
            route.getOriginator().value(0).orWith(route.getLocalPref().value(100)),
            route.getProtocolHistory().value(RoutingProtocol.BGP).andWith(clusterOne.id()),
            route.getWeight().value(5).orWith(ibgp.id()));
    BgpSteps steps = new BgpSteps(net.tbdd());
    int checked = 0;
    for (NodeRecord record : configs.keySet()) {
      for (Edge edge : record.instantiate(info).getAllIncomingEdges()) {
        List<RouteStep> all = new ArrayList<>();
        if (edge.hasSrcNode()) {
          all.add(steps.send(edge));
        }
        all.add(steps.sentProtocol(edge));
        all.addAll(steps.postExport(edge, true));
        all.addAll(steps.postExport(edge, false));
        all.add(steps.receive(edge));
        for (RouteStep step : all) {
          for (BDD q : constraints) {
            BDD postPre = step.post(step.pre(q.id()));
            assertTrue("post(pre(q)) implies q over " + edge, postPre.imp(q).isOne());
            BDD prePost = step.pre(step.post(q.id()));
            assertTrue("q implies pre(post(q)) over " + edge, q.imp(prePost).isOne());
            checked++;
          }
        }
        BgpSteps.freeAll(all);
      }
    }
    assertTrue(checked > 0);
  }
}
