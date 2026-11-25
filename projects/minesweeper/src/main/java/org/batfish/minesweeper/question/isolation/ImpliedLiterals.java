package org.batfish.minesweeper.question.isolation;

import static com.google.common.base.Preconditions.checkArgument;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import javax.annotation.Nonnull;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;

/// The literals that a BDD implies: the variables that have the same value in every satisfying
/// assignment, at that value.
final class ImpliedLiterals {
  private ImpliedLiterals() {}

  /// The conjunction of the literals that the BDD implies (one if it implies none). Found in a
  /// single pass over the BDD's nodes: a node implies its variable is true if its low child is
  /// false, false if its high child is false, and otherwise neither; and it implies a literal on
  /// another variable if each child that is not false implies it. Does not consume the BDD, which
  /// must not be false.
  static @Nonnull BDD of(@Nonnull BDD bdd) {
    checkArgument(!bdd.isZero(), "a false BDD implies every literal");
    Map<BDD, Set<Integer>> memo = new HashMap<>();
    Set<Integer> literals = implied(bdd.id(), memo);
    BDDFactory factory = bdd.getFactory();
    BDD cube = factory.one();
    for (int literal : literals) {
      cube.andWith(literal > 0 ? factory.ithVar(literal - 1) : factory.nithVar(-literal - 1));
    }
    memo.keySet().forEach(BDD::free);
    return cube;
  }

  /// The literals the node implies, each encoded as the variable's number plus one, negated for a
  /// false value. Takes ownership of the node, which the memo keeps or which is freed. Callers must
  /// not change the returned set.
  private static Set<Integer> implied(BDD node, Map<BDD, Set<Integer>> memo) {
    if (node.isOne()) {
      node.free();
      return Set.of();
    }
    Set<Integer> cached = memo.get(node);
    if (cached != null) {
      node.free();
      return cached;
    }
    int var = node.var();
    BDD low = node.low();
    BDD high = node.high();
    Set<Integer> result;
    if (low.isZero()) {
      low.free();
      result = new HashSet<>(implied(high, memo));
      result.add(var + 1);
    } else if (high.isZero()) {
      high.free();
      result = new HashSet<>(implied(low, memo));
      result.add(-(var + 1));
    } else {
      result = new HashSet<>(implied(low, memo));
      result.retainAll(implied(high, memo));
    }
    memo.put(node, result);
    return result;
  }
}
