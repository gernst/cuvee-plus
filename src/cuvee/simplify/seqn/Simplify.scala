package cuvee.simplify.seqn

import cuvee.Config
import cuvee.Debug
import cuvee.pipe.Transform
import cuvee.core._
import cuvee.simplify.Poly
import cuvee.simplify.Rewrite
import cuvee.simplify.Rules
import cuvee.simplify.Simplify.arith
import cuvee.simplify.Simplify.as
import cuvee.simplify.Simplify.distinct
import cuvee.simplify.Simplify.div
import cuvee.simplify.Simplify.eps
import cuvee.simplify.Simplify.is
import cuvee.simplify.Simplify.lam
import cuvee.simplify.Simplify.let
import cuvee.simplify.Simplify.mod
import cuvee.simplify.Simplify.not
import cuvee.simplify.Simplify.old
import cuvee.simplify.Simplify.poly

// a phase of the simplifier of sequents (ideas/simplify.md, second generation): rules with conditions are tried while
// `depth` is positive, their conditions simplified at depth - 1, so that the cheap phase (depth 1) decides them by
// normalization, unconditional rules, and the context, and the expensive phase (depth 3) by conditional rules, too;
// the contexts that it builds get the instances of their clauses if `instantiate` (see settle)
case class Simplifier(config: Config, state: State, rules: Rules, depth: Int, instantiate: Boolean):
  // a sequent simplified in a context: its variables are renamed apart from the scope of the context, its facts
  // simplified each in the context of the others (see part), the result normalized by the laws of units, and the
  // variables that literals define eliminated, after which it is simplified again, since its facts changed; what the
  // last simplification learned is reused if it was in the same context (see Learned), the names of the variables
  // included, which that one chose
  def simplify(ctx: Context, seqn: Seqn): Seqn =
    val (xs, bound, parts) =
      seqn.learned match
        case Some(Learned(base, bound, parts)) if base eq ctx =>
          (seqn.xs, bound, parts)

        case _ =>
          val (xs_, re) = Subst.rename(seqn.xs, ctx.scope)
          val renamed =
            for fact <- seqn.facts
            yield fact.subst(re)
          (xs_, ctx.bind(xs_), Part.of(renamed))

    // the terms of the facts are known, at which the clauses of the context are instantiated
    val known = settle(bound.know(parts.facts, Nil))
    val (ys, parts_) = part(known, parts)
    val bound_ = if ys.isEmpty then known else known.bind(ys)
    val seqn_ = Seqn.normalize(xs ++ ys, parts_.facts)
    Seqn.define(seqn_) match
      case Some(seqn__) =>
        simplify(ctx, seqn__)

      case None if seqn_.facts == parts_.facts =>
        Seqn(seqn_.xs, seqn_.facts)(Some(Learned(ctx, bound_, parts_)))

      case None =>
        seqn_

  // the facts of parts simplified one after the other, each in the context of the others, those before it simplified
  // already and those after it as they are, by halves: the left part in the context of the right one as it is, the
  // right one in that of the left one simplified, so that each fact enters log n contexts and never its own; the
  // variables that the simplified facts bind in the prefix of the sequent first; a context of a half is reused while
  // its base is the same object and its facts are equal (see Halves), and a fact that simplified to itself in the same
  // context at least as deep is not simplified again, so that only new and changed facts and those whose context
  // changed are visited
  def part(ctx: Context, part: Part): (List[Var], Part) =
    part match
      case Part.Empty =>
        (Nil, part)

      case Part.Leaf(_, Some((seen, depth_))) if (seen eq ctx) && depth_ >= depth =>
        Debug.count("seqn reused at depth " + depth)
        (Nil, part)

      case Part.Leaf(fact, _) =>
        val (xs, facts) = this.fact(ctx, fact)
        facts match
          case List(`fact`) if xs.isEmpty => (Nil, Part.Leaf(fact, Some((ctx, depth))))
          case _                          => (xs, Part.of(facts))

      case Part.Pair(left, right, halves) =>
        val rightFacts = right.facts
        val leftContext =
          halves match
            case Some(h) if (h.base eq ctx) && h.right == rightFacts => h.leftContext
            case _                                                   => settle(ctx.assume(rightFacts))
        val (xs, left_) = this.part(leftContext, left)
        val leftFacts = left_.facts
        val rightContext =
          halves match
            case Some(h) if (h.base eq ctx) && h.xs == xs && h.left == leftFacts => h.rightContext
            case _                                                               => settle(ctx.bind(xs).assume(leftFacts))
        val (ys, right_) = this.part(rightContext, right)
        val halves_ = Halves(ctx, rightFacts, leftContext, xs, leftFacts, rightContext)
        (xs ++ ys, Part.Pair(left_, right_, Some(halves_)))

  // the context with its fresh instances processed (ideas/simplify.md, "Instantiation, after resolution"): each is
  // simplified as a fact by the cheap simplifier, which does not instantiate (see derive), which makes further instances
  // fresh, at the terms of its facts; the pending ones whose terms its facts touch are fresh again (see
  // Context.assume); this terminates, since instances are made once and their generations are bounded
  def settle(ctx: Context): Context =
    val fresh = ctx.forwarding.fresh
    if !instantiate || fresh.isEmpty
    then ctx
    else
      val cleared = ctx.copy(forwarding = ctx.forwarding.copy(fresh = Nil))
      val settled =
        fresh.foldLeft(cleared): (ctx, pair) =>
          val (instance, generation) = pair
          derive(ctx, instance, generation)
      settle(settled)

  // the context with the facts of an instance, simplified as a fact (see settle): its conjuncts that are units, literals
  // other than conditionals, are facts of its generation, the others are pending each on its own, their terms known,
  // so that the instances at them can decide them, e.g. LitInt(0) == 0 for 1 < LitInt(0)
  def derive(ctx: Context, instance: Seqn, generation: Int): Context =
    Debug.count("seqn instance")
    val normal = Simplifier(config, state, rules, Simplify.cheap, false)
    val (xs, facts) = normal.fact(ctx, Fact.Node(instance, false))
    val units =
      for
        case fact @ Fact.Literal(phi, _) <- facts
        if !Simplify.conditional(phi)
      yield fact
    val open =
      for
        fact <- facts
        if !units.contains(fact)
      yield fact match
        case Fact.Node(seqn, _)   => (seqn, generation)
        case Fact.Literal(phi, _) => (Seqn(Nil, List(Fact.Literal(not(phi), false)))(None), generation)

    val assumed = if units.isEmpty then ctx else ctx.bind(xs).assume(units, generation)
    if units.nonEmpty then Debug.count("seqn instance productive")
    val waiting =
      open.foldLeft(assumed.forwarding): (forwarding, pair) =>
        val (seqn, generation) = pair
        forwarding.wait(seqn, generation)
    val forwarding = waiting.known(assumed.classes, facts.filterNot(units.contains), generation)
    assumed.copy(forwarding = forwarding)

  // a fact simplified in its context: a literal as a formula, which the context decides (see simplify), and which is
  // taken apart into facts again; a nested sequent as a sequent, which is no fact if the context has it already, and is
  // flattened by the laws of units and associativity (see Seqn.nested)
  def fact(ctx: Context, fact: Fact): (List[Var], List[Fact]) =
    fact match
      case Fact.Literal(phi, concl) =>
        Debug.count("seqn literal at depth " + depth)
        Seqn.facts(ctx.scope, simplify(ctx, phi), concl)

      case Fact.Node(seqn, concl) =>
        val seqn_ = simplify(ctx, seqn)
        if ctx.implied(seqn_)
        then (Nil, Nil)
        else
          Seqn.nested(ctx.scope, seqn_.xs, (Nil, seqn_.facts), concl) match
            // the node itself, with what it learned
            case (Nil, List(Fact.Node(`seqn_`, `concl`))) => (Nil, List(Fact.Node(seqn_, concl)))
            case flattened                                => flattened

  // a formula inside a term, e.g. the test of a conditional, as the sequent of its goal
  def formula(ctx: Context, phi: Expr): Expr =
    simplify(ctx, Seqn.goal(phi)).formula

  // `expr` simplified in the context `ctx`: simplified by its kind (see once), rewritten by a rule and simplified again,
  // or else written as the root of its class, and, if it is a formula, decided by the context, which compares facts
  // and formulas in normal form, hence afterwards
  def simplify(ctx: Context, expr: Expr): Expr =
    val expr_ = once(ctx, expr)
    Debug.count("seqn step at depth " + depth)
    Rewrite(state, rules, ctx.classes, expr_, depth > 0, holds(ctx, _)) match
      case Some(expr__) =>
        Debug.count("seqn rewrite at depth " + depth)
        simplify(ctx, expr__)

      case None =>
        val root = ctx.canon(expr_)
        if root.typ == Sort.bool && ctx.implied(root) then True
        else if root.typ == Sort.bool && ctx.denied(root) then False
        else root

  def simplify(ctx: Context, exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield simplify(ctx, expr)

  // a term of arithmetic, or an argument of a comparison or equation, with the solutions of the context substituted
  // for its factors, which the helper of the arithmetic then normalizes, one level only (see Context.solution)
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

  // one step by the kind of `expr`: its arguments are simplified first, in the context of their position, then the
  // helper of its kind builds the result in normal form; the logical connectives and quantifiers inside a term are a
  // sequent of their own (see formula); the test of ite, the guard of a case of a choice, and the condition of a case
  // of a match are facts in its branch or result; the variables of binders are renamed apart from the scope of the
  // context, which writes its terms below the binders, too; the combinators of trace equation systems are kept
  def once(ctx: Context, expr: Expr): Expr =
    expr match
      case _: Var | _: Lit | True | False =>
        expr

      case Imp(_, _) | And(_) | Or(_) | Bind(_, _, _) =>
        formula(ctx, expr)

      case Not(phi) =>
        not(simplify(ctx, phi))

      case Eq(left, right) =>
        val left_ = solve(ctx, simplify(ctx, left))
        val right_ = solve(ctx, simplify(ctx, right))
        cuvee.simplify.Simplify.eq(left_, right_)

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
        val updates_ =
          for update <- updates
          yield upd(ctx, update)
        eps(expr.typ, updates_)

      case Lam(bound, body, typ) =>
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx.bind(bound_), re(body))
        lam(bound_, body_, typ)

      case Let(bound, args, body) =>
        val args_ = simplify(ctx, args)
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx.bind(bound_), re(body))
        let(bound_, args_, body_)

      case Match(arg, cases) =>
        val arg_ = simplify(ctx, arg)
        val cases_ =
          for cs <- cases
          yield case_(ctx, cs)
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
  // their names, unless the context mentions them
  def case_(ctx: Context, cs: Case): Case =
    val Case(pat, body, cond) = cs
    val (_, re) = Subst.rename(pat.free.toList, ctx.scope)
    val pat_ = re(pat)
    val ctx_ = ctx.bind(pat_.free.toList)
    val cond_ = simplify(ctx_, re(cond))
    val body_ = simplify(ctx_.assume(cond_), re(body))
    Case(pat_, body_, cond_)

// the transform: the axioms of the new commands are one sequent in refutation form, in the context of the axioms
// flushed before (`prefix`, e.g. a prelude in front of a push); its summary replaces them where the last of them
// was, preceded by the declarations of the constants that its prefix binds; each goal is a sequent of its own in the
// context of the summary
object Simplify extends Transform:
  // the depth of the conditions of rules in the cheap and in the expensive phase, and the bound on the rounds
  val cheap = 1
  val expensive = 3
  val rounds = 64

  // the bound on the generations of instances (see Forwarding), and on the case splits that a sequent tries
  val generations = 3
  val splits = 4

  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val start = System.currentTimeMillis
    val rules = Rules(state)
    val assumptions =
      for case Assert(Axiom, Nil, phi, _) <- prefix
      yield phi
    val axioms =
      for case Assert(Axiom, Nil, phi, _) <- cmds
      yield phi
    val position = cmds.lastIndexWhere:
      case Assert(Axiom, Nil, _, _) => true
      case _                        => false

    // the prelude registers its rules but not its terms (set of support)
    val forwarding = Forwarding.empty.copy(patterns = patterns(prefix), bound = generations)
    val prelude = assumptions.foldLeft(Context.empty.copy(forwarding = forwarding))(_.assume(_))
    val outer = prelude.copy(forwarding = prelude.forwarding.copy(support = true))
    val refutation = simplify(config, state, rules, outer, Seqn.refutation(axioms))
    val (consts, facts) = summary(refutation)
    val ctx = facts.foldLeft(outer)(_.assume(_))

    val cmds_ =
      for (cmd, index) <- cmds.zipWithIndex
      yield cmd match
        case Assert(Axiom, Nil, _, _) if index == position =>
          consts.map(DeclareFun(_, Attrs.empty)) ++ facts.map(Assert(Axiom, Nil, _, Attrs.empty))

        case Assert(Axiom, Nil, _, _) =>
          Nil

        case Assert(justify, params, phi, attrs) =>
          val goal = simplify(config, state, rules, ctx, Seqn.goal(phi))
          List(Assert(justify, params, goal.formula, attrs))

        case _ =>
          List(cmd)

    Debug.stats("seqn", System.currentTimeMillis - start)
    (cmds_.flatten, last)

  // the sequent simplified in the context `ctx`: cheap rounds as long as they change it, then an expensive round, and
  // again, until the expensive round changes nothing either, at most `rounds` rounds in all; the terms that the
  // sequent contained in any round stay known in its context, so that rewriting does not lose the terms at which
  // triggers match, e.g. the fuel of a function of Dafny or LitInt(2) once it is 2 (ideas/simplify.md, "Rewriting into
  // the classes"); knowing a term asserts nothing, so this is sound also for terms with variables bound in the sequent
  def simplify(config: Config, state: State, rules: Rules, ctx: Context, seqn: Seqn): Seqn =
    val cheap = Simplifier(config, state, rules, this.cheap, true)
    val expensive = cheap.copy(depth = this.expensive)
    simplify(cheap, expensive, ctx, seqn, rounds)

  def simplify(cheap: Simplifier, expensive: Simplifier, ctx: Context, seqn: Seqn, budget: Int): Seqn =
    if budget == 0
    then seqn
    else
      Debug.count("seqn round")
      val known = ctx.know(Nil, seqn.literals)
      val seqn_ = cheap.simplify(known, seqn)
      if seqn_ != seqn
      then simplify(cheap, expensive, known, seqn_, budget - 1)
      else
        val seqn__ = expensive.simplify(known, seqn)
        if seqn__ == seqn
        then split(cheap, known, seqn)
        else simplify(cheap, expensive, known, seqn__, budget - 1)

  // the sequent closed by a case split, if each case, a fact added, closes in cheap rounds (see Cases), the sequent as
  // it is otherwise, so that splits never make it larger
  def split(cheap: Simplifier, ctx: Context, seqn: Seqn): Seqn =
    if seqn.closed
    then seqn
    else
      val facts = ctx.bind(seqn.xs).assume(seqn.facts)
      val proved =
        Cases.splits(facts, seqn, splits).exists: cases =>
          cases.forall: phi =>
            val (ys, added) = Seqn.facts(facts.scope, phi, false)
            Debug.count("seqn case")
            closes(cheap, ctx, Seqn(seqn.xs ++ ys, added ++ seqn.facts)(None), rounds)
      if proved
      then Seqn(Nil, List(Fact.Literal(False, false)))(None)
      else seqn

  // whether cheap rounds close a sequent, as long as they change it, at most `budget`; several, since the terms at
  // which clauses are instantiated may occur only after a round, e.g. the read a[t] of a write a[i := v][t] once t != i
  def closes(cheap: Simplifier, ctx: Context, seqn: Seqn, budget: Int): Boolean =
    val seqn_ = cheap.simplify(ctx.know(Nil, seqn.literals), seqn)
    seqn_.closed || seqn_ != seqn && budget > 1 && closes(cheap, ctx, seqn_, budget - 1)

  // whether a formula is a conditional, which counts as undecided (see Simplifier.derive)
  def conditional(phi: Expr): Boolean =
    phi match
      case Ite(_, _, _) => true
      case _            => false

  // the patterns of the quantified axioms among the commands, by the clause that each one is (see Forward.patterns)
  def patterns(cmds: List[Cmd]): Map[Seqn, List[List[Expr]]] =
    val pairs =
      for
        (phi, patterns) <- cuvee.simplify.Forward.patterns(cmds).toList
        case (Nil, List(Fact.Node(clause, _))) <- List(Seqn.facts(Set(), phi, false))
      yield clause -> patterns
    pairs.toMap

  // the facts of a refutation as assertions, the variables of its prefix as constants of their names
  def summary(seqn: Seqn): (List[Fun], List[Expr]) =
    val consts =
      for x <- seqn.xs
      yield Fun(x.name, Nil, Nil, x.typ)
    val su = Subst.from(seqn.xs, consts.map(App(_, Nil)))
    val facts =
      for fact <- seqn.facts
      yield su(fact.assumption)
    (consts, facts)
