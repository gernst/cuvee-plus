package cuvee.simplify

import util.Name
import cuvee.core._

// a rewrite rule lhs = rhs if all of conds hold, in their order: `params` are its variables, bound by matching the
// left-hand side, an application, and by the conditions that bind variables (see Simplify.conditions); other
// variables, e.g. those of the goal in a rule of one of its facts, match only the terms of their class; the types of
// the variables may have parameters, which are instantiated by the terms that the variables are bound to (see
// Rewrite.instantiate); `ordered` are pairs of variables whose bindings must be in the order of terms, by which a rule
// that permutes its arguments terminates (ordered rewriting), e.g. one that sorts the writes of an array by their
// indices
case class Rule(name: String, params: List[Var], lhs: App, rhs: Expr, conds: List[Expr], ordered: List[(Var, Var)])

object Rule:
  // a rule whose variables are all of its free variables, e.g. a peephole rule or a definition
  def apply(name: String, lhs: App, rhs: Expr, conds: List[Expr], ordered: List[(Var, Var)]): Rule =
    val params = (lhs.free ++ rhs.free ++ conds.flatMap(_.free)).toList
    Rule(name, params, lhs, rhs, conds, ordered)

  // the rule of an axiom as written (ideas/simplify.md, "Plan: the cheap simplifier"): forall xs. c₁ && ... && cₙ ==>
  // lhs == rhs is lhs → rhs if the conditions hold, an atom, a comparison included, is the rule atom → true, a negated
  // atom atom → false; the left-hand side is an application that is no arithmetic, the conditions bind the variables
  // that it does not (see modes); none if the axiom is none of these
  def axiom(name: String, phi: Expr): Option[Rule] =
    phi match
      case All(xs, body) =>
        val (conds, concl) = premises(body)
        val oriented =
          concl match
            case Eq(lhs @ App(_, _, _, args), rhs) if args.nonEmpty && !lhs.isArith && lhs != rhs => Some((lhs, rhs))
            case Eq(_, _)                                                                      => None
            case Not(atom @ App(_, _, _, args)) if args.nonEmpty && !atom.isArith              => Some((atom, False))
            case atom @ App(_, _, _, args) if args.nonEmpty && !atom.isArith                   => Some((atom, True))
            case _                                                                             => None
        for
          (lhs, rhs) <- oriented
          if anchored(lhs) && modes(xs.toSet, lhs, rhs, conds)
        yield Rule(name, xs, lhs, rhs, conds, Nil)

      case _ =>
        None

  // whether a left-hand side anchors its matches at an application: a comparison only if a factor of the difference of
  // its sides is an application with arguments, since one whose summands are variables matches every comparison, a
  // variable taking the rest (see Matching), e.g. q >= 1 of pow4(q) ==> q >= 1
  def anchored(lhs: App): Boolean =
    Matching.comparison(lhs) match
      case Nil =>
        true

      case (_, _, (_, monos)) :: _ =>
        monos.exists((_, factors) => factors.exists { case App(_, _, _, args) => args.nonEmpty; case _ => false })

  // the conditions and the conclusion of an implication, nested ones included
  def premises(body: Expr): (List[Expr], Expr) =
    body match
      case Imp(ant, suc) =>
        val (conds, concl) = premises(suc)
        (And.flatten(ant) ++ conds, concl)

      case _ =>
        (Nil, body)

  // the rule of a quantified fact of the goal in normal form (see Clause), whose literals are atoms: an atom among the
  // succedents that is no equation or comparison and binds all variables is atom → true if the antecedents hold, and
  // without succedents, the last such atom among the antecedents is atom → false if the others hold; the rule is not
  // oriented as written, and its fact gives no instances (see Context.admit)
  def local(phi: Expr): Option[Rule] =
    phi match
      case Clause(ys, ant, suc) if ys.nonEmpty && (ant ++ suc).forall(Clause.isAtomic) =>
        def atom(psi: Expr) =
          psi match
            case App(fun, _, _, args) =>
              args.nonEmpty && fun != Fun.eq_ && !psi.isArith && !psi.isComparison && ys.forall(psi.free.contains)
            case _ =>
              false

        suc match
          case List(concl @ App(_, _, _, _)) if atom(concl) =>
            Some(Rule("local", ys, concl, True, ant, Nil))

          case Nil =>
            ant.lastIndexWhere(atom) match
              case -1 =>
                None

              case i =>
                val App(fun, inst, typ, args) = ant(i): @unchecked
                Some(Rule("local", ys, App(fun, inst, typ, args), False, ant.patch(i, Nil, 1), Nil))

          case _ =>
            None

      case _ =>
        None

  // whether the conditions bind the variables of a rule that its left-hand side does not, in their order, so that each
  // condition is decided when its variables are bound: an equation with the variables of one side bound binds those of
  // the other, which is matched (see Simplify.conditions), an atom that is no equation, comparison, or arithmetic binds
  // its variables by the facts that it matches; the right-hand side mentions bound variables only
  def modes(xs: Set[Var], lhs: Expr, rhs: Expr, conds: List[Expr]): Boolean =
    val bound =
      conds.foldLeft(Option(lhs.free intersect xs)): (bound, cond) =>
        bound.flatMap: bound =>
          val unbound = (cond.free intersect xs) -- bound
          if unbound.isEmpty
          then Some(bound)
          else
            cond match
              case Eq(left, right) if ((left.free intersect xs) -- bound).isEmpty  => Some(bound ++ unbound)
              case Eq(left, right) if ((right.free intersect xs) -- bound).isEmpty => Some(bound ++ unbound)
              case Eq(_, _)                                                        => None
              case App(_, _, _, args) if args.nonEmpty && !cond.isArith && !cond.isComparison =>
                Some(bound ++ unbound)
              case _ =>
                None
    bound.exists(bound => ((rhs.free intersect xs) -- bound).isEmpty)

// the rules by the function at the top of their left-hand sides, in the order in which they are tried
case class Rules(rules: Map[Fun, List[Rule]]):
  def apply(fun: Fun): List[Rule] =
    rules.getOrElse(fun, Nil)

  // the rules with further ones, tried after them; a rule whose left-hand side is a comparison under the functions of
  // comparisons in normal form, < and <= of its ring, which it matches by the difference of the sides (see Matching)
  def ++(more: List[Rule]): Rules =
    val rules_ =
      for
        rule <- more
        fun <- Rules.keys(rule.lhs)
      yield fun -> rule
    val indexed =
      rules_.foldLeft(rules): (rules, pair) =>
        val (fun, rule) = pair
        rules + (fun -> (rules.getOrElse(fun, Nil) :+ rule))
    Rules(indexed)

object Rules:
  val empty = Rules(Map())

  // the functions under which a rule is tried, those of comparisons in normal form for a comparison
  def keys(lhs: App): List[Fun] =
    Matching.comparison(lhs) match
      case (ring, _, _) :: _ if ring.typ == Sort.int => List(Fun.int.le, Fun.int.lt)
      case (_, _, _) :: _                            => List(Fun.real.le, Fun.real.lt)
      case Nil                                       => List(lhs.fun)

  // the rules of a problem: the peephole rules of the theories and the definitions of its functions
  def apply(state: State): Rules =
    val rules = ite ++ arrays ++ arithmetic ++ definitions(state)
    Rules(rules.groupBy(_.lhs.fun))

  // a remainder of a number that is less than the divisor is that number, e.g. (x + 2) mod 2^32 for 0 <= x <= 98
  def arithmetic: List[Rule] =
    val x = Var(Name("x", None), Sort.int)
    val n = Var(Name("n", None), Sort.int)

    List(
      Rule("mod-range", App(Fun.int.mod, List(x, n)), x, List(Ints.le(Ints.zero, x), Ints.lt(x, n)), Nil)
    )

  // the definitions of the functions that are not recursive, also not through others, as rules that unfold them, by
  // which e.g. a function of a prelude, truth(x) for x != 0 of C, reads as what it means
  def definitions(state: State): List[Rule] =
    val calls =
      for (key, body) <- state.fundefs
      yield key -> body.funs.map(fun => (fun.name, fun.arity)).filter(state.fundefs.contains)

    // the definitions that `todo` call, transitively, besides those in `seen`
    def reach(todo: List[(Name, Int)], seen: Set[(Name, Int)]): Set[(Name, Int)] =
      todo match
        case Nil                                   => seen
        case key :: rest if seen.contains(key)     => reach(rest, seen)
        case key :: rest                           => reach(calls(key).toList ++ rest, seen + key)

    for
      (key, body) <- state.fundefs.toList
      if !reach(calls(key).toList, Set()).contains(key)
      fun = state.funs(key)
    yield Rule(fun.name.toString, App(state, fun, fun.formals), body, Nil, Nil)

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

  // read over write, at an index of the class of the written one by its pattern, and at one equal to it or different
  // from it by the context, e.g. by the simplex for indices of arithmetic, otherwise as a conditional of both cases,
  // which the clauses take apart into literals, each decided in the context of the others (no case split);
  // writes that are overwritten or write back what is stored already, writes to different indices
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
      Rule("select-store-equal", App(Fun.select, List(Store(a, j, v), i)), v, List(Eq(i, j)), Nil),
      Rule("select-store-other", App(Fun.select, List(Store(a, j, v), i)), Select(a, i), List(Not(Eq(i, j))), Nil),
      Rule("select-store-ite", App(Fun.select, List(Store(a, j, v), i)), Ite(Eq(i, j), v, Select(a, i)), Nil, Nil),
      Rule("store-store", App(Fun.store, List(Store(a, i, v), i, w)), Store(a, i, w), Nil, Nil),
      Rule("store-select", App(Fun.store, List(a, i, Select(a, i))), a, Nil, Nil),
      Rule("store-commute", App(Fun.store, List(Store(a, j, v), i, w)), Store(Store(a, i, w), j, v), List(Not(Eq(i, j))), List((i, j))),
      Rule("eq-store", App(Fun.eq_, List(Store(a, i, v), a)), Eq(Select(a, i), v), Nil, Nil),
      Rule("eq-store", App(Fun.eq_, List(a, Store(a, i, v))), Eq(Select(a, i), v), Nil, Nil)
    )
