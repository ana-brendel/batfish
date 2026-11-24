package org.batfish.minesweeper.question.verificationutilities;

import java.util.ArrayList;
import java.util.List;
import javax.annotation.Nonnull;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;

/// One step of BGP's own processing of a route (not a routing policy), described as a relation
/// between the route before the step and the route after it, so that one description serves both
/// directions of reasoning: invariant inference works backward through it (pre), and the analysis
/// of what can reach each location works forward through it (post).
///
/// The step drops some routes, and otherwise goes one of several ways (cases). A case applies when
/// its guard holds of the route before the step; the route after it then has the case's values for
/// the variables they assign, any values at all for the case's unknown variables, and is otherwise
/// unchanged. Several cases may apply to one route when the step's outcome is not known (for
/// example, over a session whose type is unknown); a route to which no case applies does not get
/// past the step.
public final class RouteStep {
  /// One way the step can go. The guard is a constraint on the route before the step; the values
  /// are a conjunction of literals over the variables they assign (one for none); the unknown
  /// variables are a conjunction of variables (one for none). The step takes ownership of all
  /// three.
  public record Case(@Nonnull BDD guard, @Nonnull BDD values, @Nonnull BDD unknown) {
    /// A case that applies to every route and assigns the given values
    public static Case assigning(BDD values) {
      return new Case(values.getFactory().one(), values, values.getFactory().one());
    }
  }

  private final @Nonnull BDDFactory _factory;
  private final @Nonnull BDD _dropped;
  private final @Nonnull List<Case> _cases;
  /// for each case, the variables it changes: those it assigns and those it makes unknown
  private final @Nonnull List<BDD> _changedByCase;
  /// the variables that some case changes
  private final @Nonnull BDD _changed;
  /// the routes to which no case applies
  private final @Nonnull BDD _uncovered;

  /// A step that drops the given routes and otherwise goes one of the given ways. Takes ownership
  /// of the dropped routes and the cases.
  public RouteStep(@Nonnull BDDFactory factory, @Nonnull BDD dropped, @Nonnull List<Case> cases) {
    _factory = factory;
    _dropped = dropped;
    _cases = List.copyOf(cases);
    _changedByCase = new ArrayList<>();
    BDD changed = factory.one();
    BDD covered = factory.zero();
    for (Case c : _cases) {
      BDD vars = c.values().support().andWith(c.unknown().id());
      changed.andWith(vars.id());
      _changedByCase.add(vars);
      covered.orWith(c.guard().id());
    }
    _changed = changed;
    _uncovered = covered.not();
    covered.free();
  }

  /// A step that drops nothing and gives every route the given values
  public static RouteStep assigning(@Nonnull BDD values) {
    BDDFactory factory = values.getFactory();
    return new RouteStep(factory, factory.zero(), List.of(Case.assigning(values)));
  }

  /// The routes before the step that it drops, or that it turns only into routes satisfying the
  /// constraint: the weakest precondition of the constraint. If the constraint mentions none of the
  /// variables the step changes, this is the constraint itself (with the routes the step drops or
  /// no case applies to), computed without building anything per case. Consumes the constraint.
  public @Nonnull BDD pre(@Nonnull BDD constraint) {
    BDD result;
    if (!constraint.testsVars(_changed)) {
      result = constraint;
      if (!_uncovered.isZero()) {
        result.orWith(_uncovered.id());
      }
    } else {
      result = _factory.one();
      for (Case c : _cases) {
        BDD outcome = c.values().isOne() ? constraint.id() : constraint.restrict(c.values());
        if (!c.unknown().isOne() && outcome.testsVars(c.unknown())) {
          BDD forAll = outcome.forAll(c.unknown());
          outcome.free();
          outcome = forAll;
        }
        if (!c.guard().isOne()) {
          outcome.orWith(c.guard().not());
        }
        result.andWith(outcome);
      }
      constraint.free();
    }
    if (!_dropped.isZero()) {
      result.orWith(_dropped.id());
    }
    return result;
  }

  /// The routes after the step that some route satisfying the constraint, and not dropped, can
  /// become: the strongest postcondition of the constraint. Consumes the constraint.
  public @Nonnull BDD post(@Nonnull BDD constraint) {
    BDD live = _dropped.isZero() ? constraint : constraint.diffWith(_dropped.id());
    BDD result = _factory.zero();
    for (int i = 0; i < _cases.size(); i++) {
      Case c = _cases.get(i);
      BDD outcome = c.guard().isOne() ? live.id() : live.and(c.guard());
      if (!outcome.isZero()) {
        BDD changed = _changedByCase.get(i);
        if (!changed.isOne()) {
          outcome.existEq(changed);
        }
        outcome.andWith(c.values().id());
      }
      result.orWith(outcome);
    }
    live.free();
    return result;
  }

  /// Applies the steps, in order, forward to the constraint; consumes the constraint
  public static @Nonnull BDD postAll(@Nonnull List<RouteStep> steps, @Nonnull BDD constraint) {
    BDD result = constraint;
    for (RouteStep step : steps) {
      result = step.post(result);
    }
    return result;
  }

  /// Applies the steps backward to the constraint: the weakest precondition of taking them in
  /// order. Consumes the constraint.
  public static @Nonnull BDD preAll(@Nonnull List<RouteStep> steps, @Nonnull BDD constraint) {
    BDD result = constraint;
    for (int i = steps.size() - 1; i >= 0; i--) {
      result = steps.get(i).pre(result);
    }
    return result;
  }

  public void free() {
    for (int i = 0; i < _cases.size(); i++) {
      Case c = _cases.get(i);
      c.guard().free();
      c.values().free();
      c.unknown().free();
      _changedByCase.get(i).free();
    }
    _dropped.free();
    _changed.free();
    _uncovered.free();
  }
}
