package cuvee.simplify

import util.Name
import cuvee.core._

// a rewrite rule lhs = rhs if all of conds hold, whose variables are those of lhs, an application, which bind those of
// rhs and conds; the types of the variables may have parameters, which are instantiated by the terms that the
// variables are bound to (see Rewrite.instantiate); `ordered` are pairs of variables whose bindings must be in the
// order of terms, by which a rule that permutes its arguments terminates (ordered rewriting), e.g. one that sorts
// the writes of an array by their indices
case class Rule(name: String, lhs: App, rhs: Expr, conds: List[Expr], ordered: List[(Var, Var)])

// the rules by the function at the top of their left-hand sides, in the order in which they are tried
case class Rules(rules: Map[Fun, List[Rule]]):
  def apply(fun: Fun): List[Rule] =
    rules.getOrElse(fun, Nil)

object Rules:
  def from(rules: List[Rule]): Rules =
    Rules(rules.groupBy(_.lhs.fun))

  // the rules that the simplifier knows of every problem, the peephole rules of the theories
  val builtin: Rules =
    from(ite ++ arrays)

  // conditionals with a decided test, equal branches, also of one class, the truth values as branches, a truth value
  // as one branch, which is a connective of the test and the other branch, and a read of a conditional array as the
  // conditional of the reads, which can be decided in each branch; the test decided by the context is left to the
  // simplifier, which simplifies the branches under the test (see Simplify.once)
  def ite: List[Rule] =
    val c = Var(Name("c", None), Sort.bool)
    val p = Var(Name("p", None), Sort.bool)
    val x = Var(Name("x", None), Param.a)
    val y = Var(Name("y", None), Param.a)
    val a = Var(Name("a", None), Sort.array(Param.a, Param.b))
    val b = Var(Name("b", None), Sort.array(Param.a, Param.b))
    val i = Var(Name("i", None), Param.a)

    List(
      Rule("ite-true", App(Fun.ite, List(True, x, y)), x, Nil, Nil),
      Rule("ite-false", App(Fun.ite, List(False, x, y)), y, Nil, Nil),
      Rule("ite-same", App(Fun.ite, List(c, x, x)), x, Nil, Nil),
      Rule("ite-test", App(Fun.ite, List(c, True, False)), c, Nil, Nil),
      Rule("ite-not", App(Fun.ite, List(c, False, True)), Not(c), Nil, Nil),
      Rule("ite-imp", App(Fun.ite, List(c, p, True)), Imp(c, p), Nil, Nil),
      Rule("ite-or", App(Fun.ite, List(c, True, p)), Or(c, p), Nil, Nil),
      Rule("ite-and", App(Fun.ite, List(c, p, False)), And(c, p), Nil, Nil),
      Rule("ite-and-not", App(Fun.ite, List(c, False, p)), And(Not(c), p), Nil, Nil),
      Rule("select-ite", App(Fun.select, List(Ite(c, a, b), i)), Ite(c, Select(a, i), Select(b, i)), Nil, Nil)
    )

  // read over write, writes that are overwritten or write back what is stored already, writes to different indices
  // in the order of their indices, the least one innermost, so that two sequences of writes of the same values are one,
  // and an array equal to itself with a write exactly if it stores that value already
  def arrays: List[Rule] =
    val a = Var(Name("a", None), Sort.array(Param.a, Param.b))
    val i = Var(Name("i", None), Param.a)
    val j = Var(Name("j", None), Param.a)
    val v = Var(Name("v", None), Param.b)
    val w = Var(Name("w", None), Param.b)

    List(
      Rule("select-store", App(Fun.select, List(Store(a, i, v), i)), v, Nil, Nil),
      Rule("select-store-other", App(Fun.select, List(Store(a, j, v), i)), Select(a, i), List(Not(Eq(i, j))), Nil),
      Rule("store-store", App(Fun.store, List(Store(a, i, v), i, w)), Store(a, i, w), Nil, Nil),
      Rule("store-select", App(Fun.store, List(a, i, Select(a, i))), a, Nil, Nil),
      Rule("store-commute", App(Fun.store, List(Store(a, j, v), i, w)), Store(Store(a, i, w), j, v), List(Not(Eq(i, j))), List((i, j))),
      Rule("eq-store", App(Fun.eq_, List(Store(a, i, v), a)), Eq(Select(a, i), v), Nil, Nil),
      Rule("eq-store", App(Fun.eq_, List(a, Store(a, i, v))), Eq(Select(a, i), v), Nil, Nil)
    )
