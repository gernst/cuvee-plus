package cuvee.simplify

import util.disjoint
import util.Rational

import cuvee.Config
import cuvee.Debug
import cuvee.pipe.Transform
import cuvee.core._

// the new simplifier (ideas/simplify.md): formulas in normal form, clauses forall xs. antecedents ==> succedents,
// simplified bottom-up in context, in rounds as long as they change; every step leaves its result in normal form,
// terms by the rules of their kind (see once) and by rewrite rules modulo the classes of the context (see Rewrite),
// the boolean structure by flattening at the connective that is rebuilt (see Clause.structure)
//
// a phase of the simplifier: rules with conditions are tried while `depth` is positive, their conditions simplified at
// depth - 1, so that the cheap phase (depth 1) decides them by normalization, unconditional rules, and the context
// only, and the expensive phase (depth 3) by conditional rules, too, nested up to its depth (see Simplify.simplify),
// and by case splits if `split`
case class Simplify(config: Config, state: State, rules: Rules, depth: Int, split: Boolean):
  import Simplify.*

  // one round: the formula simplified in the context, then as a clause, so that a formula that is a literal is a goal,
  // e.g. a comparison is moved to the antecedents, and proved by cases if the phase splits
  def round(ctx: Context, phi: Expr): Expr =
    Debug.count("simplify round at depth " + depth)
    val phi_ = simplify(ctx, phi)
    val phi__ = Clause.structure(phi_)
    val phi___ = if split then cases(ctx, phi__) else phi__
    Debug.info("simplify", "round at depth " + depth + ": size " + Classes.size(phi) + " to " + Classes.size(phi___))
    phi___

  // a clause proved by the expensive means: by instances of its quantified antecedents, or by a case split, each case
  // by instances, too; true if that closes it in the cheap phase, the clause as it is otherwise, so that these means
  // never make a goal larger; the cases of a disjunction or an implication among the antecedents, of an index of a
  // write and that of a read over it being equal or not, of the values of an integer term whose bounds leave few,
  // and of the remainders by a small literal, in this order
  def cases(ctx: Context, phi: Expr): Expr =
    phi match
      case True =>
        phi

      case Clause(xs, ant, suc) =>
        val facts = ctx.assume(ant).deny(suc)
        val splits = (alternatives(ant) ++ indices(ant ++ suc) ++ values(facts, ant ++ suc)).take(Simplify.splits)
        val proved =
          closes(ctx, phi) || splits.exists: cases =>
            cases.forall: fact =>
              closes(ctx, Clause(xs, fact :: ant, suc))
        if proved then True else phi

  // whether a clause simplifies to true in the cheap phase, alone or with the instances of its quantified antecedents
  def closes(ctx: Context, phi: Expr): Boolean =
    val cheap = copy(depth = Simplify.cheap, split = false)
    cheap.round(ctx, phi) match
      case True =>
        true

      case Clause(xs, ant, suc) =>
        val instances = Simplify.instances(ctx, ant, suc).take(Simplify.instances)
        instances.nonEmpty && cheap.round(ctx, Clause(xs, instances ++ ant, suc)) == True

  // the cases of an index of a write and that of a read over it, equal or not, on Int one less than the other or the
  // other way round, since the simplex does not combine a disequation with bounds, e.g. t != i and t <= i to t < i
  def indices(phis: List[Expr]): List[List[Expr]] =
    val pairs =
      for case Select(Store(_, i, _), j) <- phis.flatMap(subterms).distinct
      yield
        if i.typ == Sort.int
        then List(Eq(i, j), Ints.lt(i, j), Ints.lt(j, i))
        else List(Eq(i, j), not(Eq(i, j)))
    pairs.distinct

  // the alternatives of the disjunctions and implications among the antecedents
  def alternatives(ant: List[Expr]): List[List[Expr]] =
    ant.collect:
      case Or(phis)      => phis
      case Imp(phi, psi) => List(not(phi), psi)

  // the equations of the integer terms of the comparisons with their values, if their bounds leave at most `splits`,
  // and of the remainders by literals up to `splits` with their possible values
  def values(facts: Context, phis: List[Expr]): List[List[Expr]] =
    val bounded =
      for
        case Comparison(con) <- phis
        case List(term) <- con.form.coeffs.keys.toList
        if term.typ == Sort.int
        case (Some(lower), Some(upper)) <- List(facts.linear.bounds(Map(List(term) -> Rational(1))))
        if lower.d.isZero && upper.d.isZero && upper.c - lower.c < Rational(Simplify.splits)
      yield
        for value <- (lower.c.num to upper.c.num).toList
        yield Eq(term, Lit(value, Sort.int))

    val remainders =
      for
        case term @ Ints.mod(_, Lit(n: BigInt, _)) <- phis.flatMap(subterms).distinct
        if 2 <= n.abs && n.abs <= Simplify.splits
      yield
        for value <- (BigInt(0) until n.abs).toList
        yield Eq(term, Lit(value, Sort.int))

    bounded.distinct ++ remainders

  // `expr` simplified in the context `ctx`: simplified by its kind (see once), rewritten by a rule and simplified again,
  // or else written as the root of its class, and, if it is a formula, decided by the context, which compares facts
  // and formulas in normal form, hence afterwards
  def simplify(ctx: Context, expr: Expr): Expr =
    val expr_ = once(ctx, expr)
    Debug.count("simplify step at depth " + depth)
    Rewrite(state, rules, ctx, expr_, depth > 0, holds(ctx, _)) match
      case Some(expr__) =>
        Debug.count("simplify rewrite at depth " + depth)
        simplify(ctx, expr__)

      case None =>
        val root = ctx.canon(expr_)
        if root.typ == Sort.bool && ctx.implied(root) then True
        else if root.typ == Sort.bool && ctx.denied(root) then False
        else root

  def simplify(ctx: Context, exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield simplify(ctx, expr)

  // a term of arithmetic, or an argument of a comparison or equation, with the solutions of the context substituted for
  // its factors (see Context.solution), which the helper of the arithmetic then normalizes: the factors of the
  // arithmetic at the top, not those below other functions, e.g. the index of a read, where a variable keeps its place;
  // one level only, the factors of the solutions are written as they are, so that solutions in terms of each other do
  // not loop; the rounds substitute further
  def solve(ctx: Context, expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if expr.isArith =>
        App(fun, inst, typ, solve(ctx, args))

      case _ =>
        ctx.solution(expr).getOrElse(expr)

  def solve(ctx: Context, exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield solve(ctx, expr)

  // the condition of a rule holds if it is simplified to true one level deeper
  def holds(ctx: Context, cond: Expr): Boolean =
    copy(depth = depth - 1).simplify(ctx, cond) == True

  // a formula rebuilt by a connective or quantifier flattened as a clause, and simplified again if a bound variable is
  // eliminated by its definition, whose occurrences change by that (see Clause.define)
  def structure(ctx: Context, phi: Expr): Expr =
    val phi_ = Clause.structure(phi)
    Clause.define(phi_) match
      case Some(phi__) => simplify(ctx, phi__)
      case None        => phi_

  // one step by the kind of `expr`: its arguments are simplified first, in the context of their position, then the
  // helper of its kind builds the result in normal form; the antecedents of a clause in the context of its negated
  // succedents, then the succedents in that of the antecedents; conjuncts and disjuncts one after the other in the
  // context of the others (see nary); the test of ite, the guard of a case of a choice, and the condition of a case of a
  // match are facts in its branch or result; connectives, negations, and quantifiers are flattened as clauses (see
  // structure); the variables of binders are renamed apart from those of the context, which writes its terms below the
  // binders, too (see Context.scope); the combinators of trace equation systems are kept
  def once(ctx: Context, expr: Expr): Expr =
    expr match
      case _: Var | _: Lit | True | False =>
        expr

      case Imp(ant, suc) =>
        val ant_ = simplify(ctx.deny(suc), ant)
        val suc_ = simplify(ctx.assume(ant_), suc)
        structure(ctx, Imp(ant_, suc_))

      case And(phis) =>
        val phis_ = nary(ctx, phis, true)
        structure(ctx, And(phis_))

      case Or(phis) =>
        val phis_ = nary(ctx, phis, false)
        structure(ctx, Or(phis_))

      case Not(phi) =>
        val phi_ = simplify(ctx, phi)
        structure(ctx, Not(phi_))

      case Bind(quant, bound, body) =>
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx, re(body))
        structure(ctx, Bind(quant, bound_, body_))

      case Eq(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Simplify.eq(left_, right_)

      case Distinct(exprs) =>
        val exprs_ = simplify(ctx, exprs)
        distinct(exprs_)

      case Ints.lt(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.lt(Ints.ring, poly(Ints.ring, left_, right_))

      case Reals.lt(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.lt(Reals.ring, poly(Reals.ring, left_, right_))

      case Ints.le(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.le(Ints.ring, poly(Ints.ring, left_, right_))

      case Reals.le(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.le(Reals.ring, poly(Reals.ring, left_, right_))

      // a > b is b < a, a >= b is b <= a
      case Ints.gt(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.lt(Ints.ring, poly(Ints.ring, right_, left_))

      case Reals.gt(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.lt(Reals.ring, poly(Reals.ring, right_, left_))

      case Ints.ge(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.le(Ints.ring, poly(Ints.ring, right_, left_))

      case Reals.ge(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        Poly.le(Reals.ring, poly(Reals.ring, right_, left_))

      case App(fun, inst, typ, args) if expr.isArith =>
        val args_ = solve(ctx, simplify(ctx, args))
        arith(fun, inst, typ, args_)

      case Ints.div(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        div(left_, right_)

      case Ints.mod(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        mod(left_, right_)

      case Ite(test, left, right) =>
        val test_ = simplify(ctx, test)
        val left_ = simplify(ctx.assume(test_), left)
        val right_ = simplify(ctx.deny(test_), right)
        Ite(test_, left_, right_)

      // a read of a lambda is its body, simplified again for the value of its variable; reads and writes of arrays are
      // otherwise left to the rules (see Rules.arrays)
      case Select(base, index) =>
        val base_ = simplify(ctx, base)
        val index_ = simplify(ctx, index)
        base_ match
          case Lam(List(x), body, _) => simplify(ctx, Subst.from(List(x), List(index_))(body))
          case _                     => Select(base_, index_)

      case Store(base, index, value) =>
        val base_ = simplify(ctx, base)
        val index_ = simplify(ctx, index)
        val value_ = simplify(ctx, value)
        Store(base_, index_, value_)

      case Is(arg, fun) =>
        val arg_ = simplify(ctx, arg)
        is(arg_, fun)

      case As(arg, typ) =>
        val arg_ = simplify(ctx, arg)
        as(arg_, typ)

      case Diff(xs, arg) =>
        val arg_ = simplify(ctx, arg)
        Diff(xs, arg_)

      case Old(arg) =>
        val arg_ = simplify(ctx, arg)
        old(arg_)

      case Prop(op, args) =>
        val args_ = simplify(ctx, args)
        Prop(op, args_)

      case Eps(updates) =>
        val updates_ = updates.map(upd(ctx, _))
        eps(expr.typ, updates_)

      case Lam(bound, body, typ) =>
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx, re(body))
        lam(bound_, body_, typ)

      // a let stays where it is, unless it is a literal of a clause, which binds its variables in its prefix, its
      // bindings becoming equations among the antecedents (see Clause.flatten)
      case Let(bound, args, body) =>
        val args_ = simplify(ctx, args)
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx, re(body))
        let(bound_, args_, body_)

      case Match(arg, cases) =>
        val arg_ = simplify(ctx, arg)
        val cases_ = cases.map(case_(ctx, _))
        Match(arg_, cases_)

      // an application of a lambda is its body, simplified again for the values of its variables
      case App(fun, inst, typ, args) =>
        val args_ = simplify(ctx, args)
        App(fun, inst, typ, args_) match
          case Apply(Lam(bound, body, _), args__) => simplify(ctx, Subst.from(bound, args__)(body))
          case expr_                              => expr_

      // the combinators of trace equation systems and recursive functions
      case _ =>
        expr

  // a case of a choice, its guard simplified, and its result under the guard
  def upd(ctx: Context, upd: Upd): Upd =
    val Upd(cond, rhs) = upd
    val cond_ = simplify(ctx, cond)
    val rhs_ = simplify(ctx.assume(cond_), rhs)
    Upd(cond_, rhs_)

  // a case of a match, its condition simplified, and its body under the condition; the variables of its pattern keep
  // their names, unless the context mentions them (see Context.scope)
  def case_(ctx: Context, cs: Case): Case =
    val Case(pat, body, cond) = cs
    val (_, re) = Subst.rename(pat.free.toList, ctx.scope)
    val cond_ = simplify(ctx, re(cond))
    val body_ = simplify(ctx.assume(cond_), re(body))
    Case(re(pat), body_, cond_)

  // the formulas `phis` simplified one after the other, each in the context of the others, those before it simplified
  // already and those after it as they are: as facts if `positive` (antecedents, conjuncts), negated otherwise
  // (succedents, disjuncts); each step is an equivalence, so two of them cannot make each other true; the halves one
  // after the other, the first in the context of the second as it is, the second in that of the first simplified, so
  // that each formula enters log n contexts, not n
  def nary(ctx: Context, phis: List[Expr], positive: Boolean): List[Expr] =
    phis match
      case Nil =>
        Nil

      case List(phi) =>
        List(simplify(ctx, phi))

      case _ =>
        val (left, right) = phis.splitAt(phis.length / 2)
        val left_ = nary(extend(ctx, right, positive), left, positive)
        val right_ = nary(extend(ctx, left_, positive), right, positive)
        left_ ++ right_

  def extend(ctx: Context, phis: List[Expr], positive: Boolean): Context =
    if positive
    then ctx.assume(phis)
    else ctx.deny(phis)

object Simplify extends Transform:
  // the depth of the conditions of rules in the cheap and in the expensive phase, and the bound on the rounds
  val cheap = 1
  val expensive = 3
  val rounds = 64

  // the bound on the case splits that the expensive phase tries per clause, and on the cases of each, and the bound on
  // the instances of quantified antecedents that it adds to a clause
  val splits = 4
  val instances = 16

  // the instances of the quantified antecedents of a clause by the terms of the clause outside quantifiers that their
  // triggers match modulo the classes (see Rewrite.bind), those not among the antecedents already
  def instances(ctx: Context, ant: List[Expr], suc: List[Expr]): List[Expr] =
    val terms = (ant ++ suc).flatMap(subterms).distinct
    val found =
      for
        case All(ys, body) <- ant
        trigger <- triggers(ys, body)
        fixed = (trigger.free -- ys).map(x => x -> (x: Expr)).toMap
        term <- terms
        Binding(su, _) <- Rewrite.bind(ctx, trigger, term, Binding(fixed, false))
        if ys.forall(su.contains)
        instance = Subst.from(ys, ys.map(su))(body)
        if !ant.contains(instance)
      yield instance
    found.distinct

  // the triggers of a quantified formula: the least applications in its body that contain all its variables and are no
  // arithmetic, formula, or variable, e.g. a[t] of forall t. 0 <= t < i ==> a[t] >= 0
  def triggers(ys: List[Var], body: Expr): List[Expr] =
    val candidates =
      for
        case term @ App(_, _, _, args) <- subterms(body)
        if args.nonEmpty && !term.isArith && term.typ != Sort.bool && ys.forall(term.free.contains)
      yield term
    candidates.filter(term => !candidates.exists(other => other != term && subterms(term).contains(other))).distinct

  // the subterms of a term below applications, the term included
  def subterms(expr: Expr): List[Expr] =
    expr match
      case App(_, _, _, args) => expr :: args.flatMap(subterms)
      case _                  => List(expr)

  // the axioms of the new commands are simplified together into facts, which replace them where the last of them was,
  // preceded by the declarations of the constants that they introduce; facts on constants that nothing else mentions
  // are dropped with the constants (see unconstrained), which preserves satisfiability, not the models; the goals are
  // simplified in the context of the facts; the other commands are kept as they are
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val start = System.currentTimeMillis
    val axioms =
      for case Assert(Axiom, Nil, phi, _) <- cmds
      yield phi
    val (consts, simplified) = this.facts(config, state, axioms)
    val declared =
      for case DeclareFun(fun, _) <- cmds if fun.formals.isEmpty
      yield fun
    val used =
      cmds.flatMap:
        case Assert(Axiom, Nil, _, _)   => Set()
        case Assert(_, _, phi, _)       => phi.funs
        case DefineFun(_, body, _)      => body.funs
        case _                          => Set()
    val (dropped, facts) = unconstrained((consts ++ declared).toSet -- used, simplified)

    val ctx = Context.empty.assume(facts)
    val position = cmds.lastIndexWhere:
      case Assert(Axiom, Nil, _, _) => true
      case _                        => false

    val cmds_ =
      for (cmd, index) <- cmds.zipWithIndex
      yield cmd match
        case Assert(Axiom, Nil, _, _) if index == position =>
          consts.filterNot(dropped).map(DeclareFun(_, Attrs.empty)) ++ facts.map(Assert(Axiom, Nil, _, Attrs.empty))

        case Assert(Axiom, Nil, _, _) =>
          Nil

        case DeclareFun(fun, _) if dropped.contains(fun) =>
          Nil

        case Assert(justify, params, phi, attrs) =>
          List(Assert(justify, params, simplify(config, state, ctx, phi), attrs))

        case _ =>
          List(cmd)

    Debug.stats("simplify", System.currentTimeMillis - start)
    (cmds_.flatten, last)

  // the facts without those that constrain a constant among `free` that no other fact mentions, which can be chosen to
  // satisfy them: a definition c = t where t does not mention c, c, or !c; repeated, since dropping a fact may leave
  // further constants to a single fact; and the constants whose facts were dropped
  def unconstrained(free: Set[Fun], facts: List[Expr]): (Set[Fun], List[Expr]) =
    val counts = facts.flatMap(_.funs).groupMapReduce(identity)(_ => 1)(_ + _)
    val droppable =
      for
        fact <- facts
        fun <- constrained(fact)
        if free.contains(fun) && counts(fun) == 1
      yield (fun, fact)

    if droppable.isEmpty
    then (Set(), facts)
    else
      val funs = droppable.map(_._1).toSet
      val (dropped, facts_) = unconstrained(free -- funs, facts.filterNot(droppable.map(_._2).contains))
      (dropped ++ funs, facts_)

  // the constant that a fact constrains on its own, if it is one that a choice of the constant satisfies
  def constrained(fact: Expr): Option[Fun] =
    fact match
      case Eq(App(fun, _, _, Nil), right) if !right.funs.contains(fun) => Some(fun)
      case Eq(left, App(fun, _, _, Nil)) if !left.funs.contains(fun)   => Some(fun)
      case App(fun, _, _, Nil)                                         => Some(fun)
      case Not(App(fun, _, _, Nil))                                    => Some(fun)
      case _                                                           => None

  // the facts `phis` simplified together, as the antecedents of the clause that they contradict each other, then
  // read back from that clause, forall xs. ant ==> suc, as exists xs. ant && !suc: the antecedents and the negated
  // succedents, grouped by their theory, where the variables xs that they introduce, e.g. those of let, are constants
  // of their names; [false] if the facts contradict each other, none if they are true
  def facts(config: Config, state: State, phis: List[Expr]): (List[Fun], List[Expr]) =
    simplify(config, state, Context.empty, Not(And(phis))) match
      case Clause(xs, ant, suc) =>
        val consts =
          for x <- xs
          yield Fun(x.name, Nil, Nil, x.typ)
        val su = Subst.from(xs, consts.map(App(_, Nil)))
        val negated =
          for phi <- suc
          yield not(phi)
        val facts = (ant ++ negated).sortBy(Clause.group)
        (consts, facts.map(su(_)))

  // the formula simplified in the context `ctx`: cheap rounds as long as they change it, then an expensive round, and
  // again, until the expensive round changes nothing either, at most `rounds` rounds in all
  def simplify(config: Config, state: State, ctx: Context, phi: Expr): Expr =
    val cheap = Simplify(config, state, Rules(state), this.cheap, false)
    val expensive = cheap.copy(depth = this.expensive, split = true)
    simplify(cheap, expensive, ctx, phi, rounds)

  def simplify(cheap: Simplify, expensive: Simplify, ctx: Context, phi: Expr, budget: Int): Expr =
    if budget == 0
    then phi
    else
      val phi_ = cheap.round(ctx, phi)
      if phi_ != phi
      then simplify(cheap, expensive, ctx, phi_, budget - 1)
      else
        val phi__ = expensive.round(ctx, phi)
        if phi__ == phi
        then phi
        else simplify(cheap, expensive, ctx, phi__, budget - 1)

  // the helpers of the terms, whose arguments are in normal form already

  // the negation of a formula in normal form, also of a fact in the context: of a comparison the comparison of the
  // other direction, e.g. b <= a of a < b; it is in normal form, too: the sides keep their positive summands, and on
  // Int the constant that < leaves on the left and <= on the right stays there (see Poly.lt, Poly.le)
  def not(phi: Expr): Expr =
    phi match
      case True                  => False
      case False                 => True
      case Not(psi)              => psi
      case Ints.lt(left, right)  => Ints.le(right, left)
      case Reals.lt(left, right) => Reals.le(right, left)
      case Ints.le(left, right)  => Ints.lt(right, left)
      case Reals.le(left, right) => Reals.lt(right, left)
      case _                     => Not(phi)

  // the difference right - left of the sides of a comparison as a normalized polynomial, the comparison is 0 < it or
  // 0 <= it in normal form (see Poly.lt, Poly.le)
  def poly(ring: Ring, left: Expr, right: Expr): Poly =
    Poly.normalize(Poly.minus(Poly.from(ring, right), Poly.from(ring, left)))

  // a sum, difference, negation, or product in normal form, the term of its normalized polynomial, from which
  // Poly.read reads it back without normalizing
  def arith(fun: Fun, inst: List[Type], typ: Type, args: List[Expr]): Expr =
    val ring = Ring(typ).get
    Poly(ring, Poly.normalize(Poly.from(ring, App(fun, inst, typ, args))))

  // equal terms, literals, and the truth values are decided; an equation with true is the other side, one with false
  // its negation; a conditional is lifted over the equation, e.g. ite(c, 1, 0) == 0 is ite(c, false, true), which is
  // !c; lambdas are equal if their bodies are for all values of their variables, which are renamed apart; equations
  // on Int and Real that remain are those of polynomials, solved if possible (see Poly.eq)
  def eq(left: Expr, right: Expr): Expr =
    (left, right) match
      case _ if left == right =>
        True

      case (Lit(a, _), Lit(b, _)) =>
        if a == b then True else False

      case (_, True)  => left
      case (True, _)  => right
      case (_, False) => not(left)
      case (False, _) => not(right)

      case (Ite(test, a, b), d) =>
        Ite(test, Simplify.eq(a, d), Simplify.eq(b, d))

      case (d, Ite(test, a, b)) =>
        Ite(test, Simplify.eq(d, a), Simplify.eq(d, b))

      case (Lam(xs, body, _), Lam(ys, body_, _)) if xs.length == ys.length =>
        val (zs, re) = Subst.rename(xs, (body.free -- xs) ++ (body_.free -- ys))
        Clause.structure(All(zs, eq(re(body), Subst.from(ys, zs)(body_))))

      case _ =>
        Ring(left.typ) match
          case Some(ring) =>
            orient(Poly.eq(ring, poly(ring, left, right)))

          case None =>
            orient(Eq(left, right))

  // an equation with its sides in one order, the same for all sorts, so that a = b and b = a are one: as a definition,
  // a variable or constant on the left of another term, a literal on the right of another term, arithmetic on the
  // right of another term, otherwise in the order of terms (see Order), e.g. x = f(y), f(x) = 0, x = 0, and f(1) =
  // f(0) + 1
  def orient(phi: Expr): Expr =
    phi match
      case Eq(left, right) =>
        (Classes.rank(left), Classes.rank(right)) match
          case (1, 0) | (1, 2) | (2, 0)              => phi
          case (0, 1) | (2, 1) | (0, 2)              => Eq(right, left)
          case _ if right.isArith && !left.isArith   => phi
          case _ if left.isArith && !right.isArith   => Eq(right, left)
          case _ if Order.less(right, left)          => Eq(right, left)
          case _                                     => phi

      case _ =>
        phi

  // false if two of the expressions are equal, true if all of them are pairwise different, e.g. literals, two
  // expressions are distinct exactly if they are not equal
  def distinct(exprs: List[Expr]): Expr =
    val eqs = for case a :: rest <- exprs.tails.toList; b <- rest yield eq(a, b)

    if eqs contains True
    then False
    else if eqs forall (_ == False)
    then True
    else
      exprs match
        case List(a, b) => not(orient(Eq(a, b)))
        case _          => Distinct(exprs)

  // SMT-LIB semantics: for n != 0, m = n * (m div n) + (m mod n) with 0 <= m mod n < |n|, division by zero is
  // unspecified and therefore left alone
  def div(left: Expr, right: Expr): Expr =
    (left, right) match
      case (Lit(m: BigInt, _), Lit(n: BigInt, _)) if n != 0 =>
        val r = m mod n.abs
        Lit((m - r) / n, Sort.int)

      case (_, Lit(n: BigInt, _)) if n == 1 =>
        left

      case (_, Lit(n: BigInt, _)) if n == -1 =>
        arith(Fun.int.uminus, Nil, Sort.int, List(left))

      case _ =>
        Ints.div(left, right)

  // by a literal n, the coefficients and the constant of the polynomial reduced modulo |n| to the residue of least
  // magnitude, e.g. (2 * x + 3) mod 2 is 1 and (x + 4294967295 * y) mod 2^32 is (x - y) mod 2^32, since multiples of n
  // do not change the remainder
  // the residue of k modulo n > 0 of least magnitude, the positive one of two
  def residue(k: BigInt, n: BigInt): BigInt =
    val r = k mod n
    if 2 * r > n then r - n else r

  def mod(left: Expr, right: Expr): Expr =
    (left, right) match
      case (Lit(m: BigInt, _), Lit(n: BigInt, _)) if n != 0 =>
        Lit(m mod n.abs, Sort.int)

      case (_, Lit(n: BigInt, _)) if n == 1 || n == -1 =>
        Ints.zero

      case (_, Lit(n: BigInt, _)) if n != 0 && left.isArith =>
        val (const, monos) = Poly.from(Ints.ring, left)
        val reduced =
          (Rational(residue(const.num, n.abs)), monos.map((coeff, factors) => (Rational(residue(coeff.num, n.abs)), factors)))
        val left_ = Poly(Ints.ring, Poly.normalize(reduced))
        if left_ == left
        then Ints.mod(left, right)
        else mod(left_, right)

      case _ =>
        Ints.mod(left, right)

  // the tester of the constructor `fun` holds for an application of `fun` itself; that it fails for an application of
  // another constructor needs to know that the other function is one, i.e. the datatypes
  def is(expr: Expr, fun: Fun): Expr =
    expr match
      case App(`fun`, _, _, _) => True
      case _                   => Is(expr, fun)

  // nested annotations of the type are one, the inner one states the same type after type checking
  def as(expr: Expr, typ: Type): Expr =
    expr match
      case As(expr_, _) => As(expr_, typ)
      case _            => As(expr, typ)

  // the value at the entry of the procedure differs only in the values of the variables
  def old(expr: Expr): Expr =
    if expr.free.isEmpty
    then expr
    else Old(expr)

  // a choice, the update of a trace: nested choices are flattened, cases whose guard is false dropped, cases with equal
  // results merged by the disjunction of their guards, and a single case is its result; without cases, the result of
  // type `typ` is not specified; only cases with equal results are merged (ideas/database.md, "Conditional stores")
  def eps(typ: Type, updates: List[Upd]): Expr =
    val possible = Eps.flatten(updates).filterNot(_.cond == False)
    val merged = possible.foldLeft(List.empty[Upd])(merge)

    merged match
      case Nil               => Unspecified(typ)
      case List(Upd(_, rhs)) => rhs
      case _                 => Eps(merged)

  // the cases `merged` with the case `upd` added: a case with an equal result takes the disjunction of both guards,
  // flattened right away
  def merge(merged: List[Upd], upd: Upd): List[Upd] =
    merged.indexWhere(other => eq(other.rhs, upd.rhs) == True) match
      case -1 =>
        merged :+ upd

      case i =>
        val Upd(cond, rhs) = merged(i)
        merged.updated(i, Upd(Clause.structure(Or(List(cond, upd.cond))), rhs))

  // eta reduction: the lambda of array type that selects the elements of an array is that array, but not one of
  // function type; and the lambda that applies a function value to its variables is that function value
  def lam(bound: List[Var], body: Expr, typ: Type): Expr =
    (bound, body, typ) match
      case (List(x), Select(base, index), Sort(Con.array, _)) if index == x && !base.free.contains(x) =>
        base

      case (_, Apply(f, args), _) if args == bound && (bound disjoint f.free) =>
        f

      case _ =>
        Lam(bound, body, typ)

  // unused bindings are dropped
  def let(bound: List[Var], args: List[Expr], body: Expr): Expr =
    val free = body.free
    val pairs = (bound zip args).filter((x, _) => free contains x)
    if pairs.isEmpty
    then body
    else Let(pairs.map(_._1), pairs.map(_._2), body)
