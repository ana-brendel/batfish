package org.batfish.minesweeper.question.reachability;

import com.fasterxml.jackson.annotation.JsonCreator;
import com.fasterxml.jackson.annotation.JsonIgnore;
import com.fasterxml.jackson.annotation.JsonProperty;
import org.apache.commons.lang3.tuple.Pair;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.questions.Question;
import org.batfish.minesweeper.question.verificationutilities.Invariant;
import org.batfish.minesweeper.question.verificationutilities.Location;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import javax.annotation.ParametersAreNonnullByDefault;
import java.util.HashMap;
import java.util.Map;
import java.util.Optional;

@ParametersAreNonnullByDefault
public final class ReachabilityQuestion extends Question {
  private static final PrefixRange DEFAULT_PREFIX = PrefixRange.fromString("0.0.0.0/0");

  private static final String PROP_PREFIX = "prefix";
  private static final String PROP_PROPERTY = "target";
  private static final String PROP_LOCATION = "location";
  private static final String PROP_ASSUMPTION_LOCATIONS = "assumption_locations";
  private static final String PROP_ASSUMPTIONS = "assumptions";
  private static final String PROP_DEFAULT_ASSUMPTION = "default_assumption";
  private static final String PROP_INGRESS = "ingress";
  private static final String PROP_EXACT_COMM = "exact_communities";
  private static final String PROP_COMPUTE_DATA_PLANE = "compute_data_plane";
  private static final String PROP_INTERFERENCE_LOOP_PREVENTION = "interference_loop_prevention";

  private final @Nonnull PrefixSpace _prefix;
  private final @Nonnull Map<Location.Builder, Invariant.Builder> _target = new HashMap<>();
  private final Location.Builders _assumption_locations;
  private final Invariant.Builders _assumptions;
  private final Invariant.Builder _default_assumption;
  private final Location.Builders _ingress;
  private final boolean _exact_communities;
  private final boolean _compute_data_plane;
  private final boolean _interference_loop_prevention;

  public ReachabilityQuestion() {
    this(DEFAULT_PREFIX, null, null, null, null, null, null, false, false, true);
  }

  private ReachabilityQuestion(
      @Nullable PrefixRange prefix,
      @Nullable Invariant.Builder target,
      @Nullable Location.Builder location,
      @Nullable Location.Builders assumptions_locations,
      @Nullable Invariant.Builders assumptions,
      @Nullable Invariant.Builder default_assumption,
      @Nullable Location.Builders ingress,
      boolean exact_communities,
      boolean compute_data_plane,
      boolean interference_loop_prevention) {
    if (target != null && location != null) {
      _target.put(location, target);
    }
    _prefix = prefix == null ? new PrefixSpace() : new PrefixSpace(prefix);
    _assumption_locations = assumptions_locations;
    _assumptions = assumptions;
    _default_assumption = default_assumption;
    _ingress = ingress;
    _exact_communities = exact_communities;
    _compute_data_plane = compute_data_plane;
    _interference_loop_prevention = interference_loop_prevention;
  }

  @JsonCreator
  private static ReachabilityQuestion jsonCreator(
      @JsonProperty(PROP_PREFIX) PrefixRange prefix,
      @JsonProperty(PROP_PROPERTY) Invariant.Builder target,
      @JsonProperty(PROP_LOCATION) Location.Builder location,
      @JsonProperty(PROP_ASSUMPTION_LOCATIONS) @Nullable Location.Builders assumption_locations,
      @JsonProperty(PROP_ASSUMPTIONS) @Nullable Invariant.Builders assumptions,
      @JsonProperty(PROP_DEFAULT_ASSUMPTION) Invariant.Builder default_assumption,
      @JsonProperty(PROP_INGRESS) Location.Builders ingress,
      @JsonProperty(PROP_EXACT_COMM) @Nullable Boolean exact_community,
      @JsonProperty(PROP_COMPUTE_DATA_PLANE) @Nullable Boolean compute_data_plane,
      @JsonProperty(PROP_INTERFERENCE_LOOP_PREVENTION) @Nullable
          Boolean interference_loop_prevention) {
    return new ReachabilityQuestion(
        prefix,
        target,
        location,
        assumption_locations,
        assumptions,
        default_assumption,
        ingress,
        exact_community != null && exact_community,
        compute_data_plane != null && compute_data_plane,
        interference_loop_prevention == null || interference_loop_prevention);
  }

  @Nonnull
  public PrefixSpace get_prefix() {
    return _prefix;
  }

  @Nullable
  public Pair<Location.Builder, Invariant.Builder> get_target() {
    return _target.entrySet().stream()
        .findFirst()
        .map(e -> Pair.of(e.getKey(), e.getValue()))
        .orElse(null);
  }

  @Nonnull
  public Optional<Location.Builders> get_assumption_locations() {
    return _assumption_locations == null ? Optional.empty() : Optional.of(_assumption_locations);
  }

  @Nonnull
  public Optional<Invariant.Builders> get_assumptions() {
    return _assumptions == null ? Optional.empty() : Optional.of(_assumptions);
  }

  @Nullable
  public Invariant.Builder get_default_assumption() {
    return _default_assumption;
  }

  @Nullable
  public Location.Builders get_ingress() {
    return _ingress;
  }

  public boolean get_exact_communities() {
    return _exact_communities;
  }

  public boolean get_compute_data_plane() {
    return _compute_data_plane;
  }

  /// Whether the interference check models BGP's loop prevention (on by default; see
  /// Infer.withoutLoopPrevention). Without it, the interference check is cheaper and still sound,
  /// but can report interference that only loop prevention rules out. The search for a good path
  /// models loop prevention regardless, since a path that loop prevention would cut is not a good
  /// path.
  public boolean get_interference_loop_prevention() {
    return _interference_loop_prevention;
  }

  @JsonIgnore
  @Override
  public boolean getDataPlane() {
    return false;
  }

  @JsonIgnore
  @Override
  public String getName() {
    return "liveness";
  }
}
