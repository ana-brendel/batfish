package org.batfish.minesweeper.question.isolation;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.Random;
import net.sf.javabdd.BDD;
import net.sf.javabdd.BDDFactory;
import net.sf.javabdd.JFactory;
import org.junit.Test;

public class ImpliedLiteralsTest {
  private static final int VARS = 8;

  private static BDDFactory factory() {
    BDDFactory factory = JFactory.init(10000, 1000);
    factory.setVarNum(VARS);
    return factory;
  }

  /// The literals the BDD implies, found one variable at a time
  private static BDD slowly(BDD bdd) {
    BDDFactory factory = bdd.getFactory();
    BDD cube = factory.one();
    for (int v = 0; v < VARS; v++) {
      if (!bdd.andSat(factory.nithVar(v))) {
        cube.andWith(factory.ithVar(v));
      } else if (!bdd.andSat(factory.ithVar(v))) {
        cube.andWith(factory.nithVar(v));
      }
    }
    return cube;
  }

  @Test
  public void impliedLiteralsOfAFormula() {
    BDDFactory f = factory();
    // x0 and not x2, whatever else holds; x1 and x3 are not determined
    BDD bdd =
        f.ithVar(0)
            .andWith(f.nithVar(2))
            .andWith(f.ithVar(1).orWith(f.ithVar(3)))
            .orWith(f.ithVar(0).andWith(f.nithVar(2)).andWith(f.ithVar(5)));
    assertEquals(f.ithVar(0).andWith(f.nithVar(2)), ImpliedLiterals.of(bdd));
    assertTrue(ImpliedLiterals.of(f.one()).isOne());
    // a single variable implies itself
    assertEquals(f.nithVar(4), ImpliedLiterals.of(f.nithVar(4)));
  }

  /// On random BDDs, the traversal finds exactly the literals that the slow method does, the BDD
  /// implies them, and what is left mentions none of their variables
  @Test
  public void impliedLiteralsMatchTheSlowMethod() {
    BDDFactory f = factory();
    Random random = new Random(0);
    for (int i = 0; i < 300; i++) {
      // a random disjunction of cubes, conjoined with a few random literals
      BDD bdd = f.zero();
      for (int c = 0; c < 1 + random.nextInt(4); c++) {
        BDD cube = f.one();
        for (int v = 0; v < VARS; v++) {
          int choice = random.nextInt(3);
          if (choice == 0) {
            cube.andWith(f.ithVar(v));
          } else if (choice == 1) {
            cube.andWith(f.nithVar(v));
          }
        }
        bdd.orWith(cube);
      }
      for (int l = 0; l < random.nextInt(3); l++) {
        int v = random.nextInt(VARS);
        bdd.andWith(random.nextBoolean() ? f.ithVar(v) : f.nithVar(v));
      }
      if (bdd.isZero()) {
        continue;
      }
      BDD implied = ImpliedLiterals.of(bdd);
      assertEquals(slowly(bdd), implied);
      assertTrue(bdd.imp(implied).isOne());
      BDD rest = bdd.restrict(implied);
      assertFalse(rest.testsVars(implied.support()));
      assertEquals(bdd, rest.and(implied));
    }
  }
}
