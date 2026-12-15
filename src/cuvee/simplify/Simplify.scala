package cuvee.simplify

import util.disjoint
import util.Rational

import cuvee.Config
import cuvee.Debug
import cuvee.pipe.Transform
import cuvee.core._

// the cheap simplifier (ideas/simplify.md, "Plan: the cheap simplifier"): formulas in normal form, clauses forall xs.
// antecedents ==> succedents, simplified bottom-up in context, in rounds at the top as long as they change; every step
// leaves its result in normal form, terms by the rules of their kind (see once) and by rewrite rules modulo the
// classes and arithmetic (see rewrite, Matching), the boolean structure by flattening at the connective that is rebuilt
// (see Clause.structure); one phase, without case splits and without a depth: the conditions of rules are decided by
// the same simplifier, and `active` are the rules whose conditions are being decided at a term, which are not tried
// there again, so that a cycle through conditions stops; `done` are the values bound to the variables of a rule whose
// conditions are being decided, which are simplified already, as arguments of the term that the rule matched, and are
// taken as they are, otherwise each nested condition would simplify them again, e.g. the remainders by 2^32 of C,
// nested in each other, each with the conditions of mod-range; `polarity` is that of the position, true in a goal,
// false in an antecedent, none at a neutral position, by which a formula is decided in an inconsistent context
case class Simplify(config: Config, state: State, rules: Rules, active: Set[(Rule, Expr)], done: Set[Expr], polarity: Option[Boolean]):
  import Simplify.*

  // one round: the formula simplified in the context that knows its terms, then as a clause, so that a formula that
  // is a literal is a goal, e.g. a comparison is moved to the antecedents
  def round(ctx: Context, phi: Expr): Expr =
    Debug.count("simplify round")
    val phi_ = simplify(ctx.know(phi), phi)
    val phi__ = Clause.structure(phi_)
    Debug.info("simplify", "round: size " + Classes.size(phi) + " to " + Classes.size(phi__))
    phi__

  // `expr` simplified in the context `ctx`: simplified by its kind (see once), rewritten by a rule and simplified again,
  // or else written as the root of its class, and, if it is a formula, decided by the context, which compares facts
  // and formulas in normal form, hence afterwards
  //
  // in an inconsistent context, a dead position, e.g. the other branch of a decided conditional or a conjunct next to
  // false, a formula is decided by its polarity, true at a positive and a neutral position, false at a negative one,
  // the value that closes the goal, both equivalent there; a term stays as it is; neither is traversed
  def simplify(ctx: Context, expr: Expr): Expr =
    if done.contains(expr)
    then expr
    else if ctx.inconsistent
    then
      Debug.count("simplify dead")
      if expr.typ == Sort.bool then polarity.fold(True)(if _ then True else False) else expr
    else if expr.typ == Sort.bool && Clause.isAtomic(expr) && !expr.isInstanceOf[Var] && expr.free.nonEmpty
    then atom(ctx.at(expr), expr)
    else atom(ctx, expr)

  // an atom or term simplified, in the context with the instances at the terms of the atom (see Context.at)
  def atom(ctx: Context, expr: Expr): Expr =
    val expr_ = once(ctx, expr)
    Debug.count("simplify step")
    rewrite(ctx, expr_) match
      case Some(expr__) =>
        Debug.count("simplify rewrite")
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

  // the instance of the right-hand side of the first rule, global or of the context, whose left-hand side matches
  // `expr`, its function at the top the term as it is, its arguments modulo the classes and arithmetic (see Matching),
  // whose bindings are ordered as it requires, whose conditions hold, binding further variables (see conditions), and
  // which is not active at `expr`; a rule that unfolds a definition the context knows applies only if its result is no
  // larger than the term, e.g. b[i] becomes v under b == a[i := v], but writes are not commuted into the definition of
  // an array, which would replace the name of the array by its definition
  def rewrite(ctx: Context, expr: Expr): Option[Expr] =
    expr match
      case App(fun, _, _, args) if args.nonEmpty =>
        val results =
          for
            rule <- (rules(fun) ++ ctx.rules(fun)).iterator
            if !active.contains((rule, expr))
            params = rule.params.toSet
            binding <- top(ctx, params, rule.lhs, expr)
            if rule.ordered.forall((x, y) => Order.less(binding.su(x), binding.su(y)))
            _ = if rule.conds.nonEmpty then Debug.count("simplify conditions of " + rule.name)
            Binding(su, unfolded) <- copy(active = active + ((rule, expr)), done = binding.su.values.toSet).conditions(ctx, params, rule.conds, binding)
            rhs = Rewrite.instantiate(state, su, rule.rhs)
            if !unfolded || Classes.size(rhs) <= Classes.size(expr)
          yield rhs
        results.nextOption()

      case _ =>
        None

  // the bindings by which a left-hand side matches a term: a comparison by the difference of its sides, an application
  // by its function at the top and its arguments modulo the classes and arithmetic
  def top(ctx: Context, params: Set[Var], lhs: App, expr: Expr): List[Binding] =
    expr match
      case App(fun, _, _, args) if Matching.comparison(lhs).isEmpty =>
        if fun == lhs.fun && args.length == lhs.args.length
        then Matching.bind(ctx.classes, params, lhs.args, args, Binding(Map(), false))
        else Nil

      case _ =>
        Matching.bind(ctx.classes, params, lhs, expr, Binding(Map(), false))

  // the bindings under which the conditions hold, in their order (see Rule.modes): a condition whose variables are
  // bound holds if it simplifies to true; an equation with unbound variables on one side simplifies the other side and
  // matches the first against its class, e.g. d == 4 * q binds q by the term of d, x == s binds x to the value of s; an
  // atom with unbound variables matches the atoms that hold in the context
  def conditions(ctx: Context, params: Set[Var], conds: List[Expr], binding: Binding): Iterator[Binding] =
    conds match
      case Nil =>
        Iterator(binding)

      case cond :: rest =>
        val unbound = (cond.free intersect params) -- binding.su.keySet
        def bound(expr: Expr) = ((expr.free intersect params) -- binding.su.keySet).isEmpty
        val bindings =
          if unbound.isEmpty
          then
            if holds(ctx, Rewrite.instantiate(state, binding.su, cond))
            then Iterator(binding)
            else Iterator.empty
          else
            cond match
              case Eq(left, right) if bound(left) =>
                val value = neutral.simplify(ctx, Rewrite.instantiate(state, binding.su, left))
                Matching.bind(ctx.classes, params, right, value, binding).iterator

              case Eq(left, right) if bound(right) =>
                val value = neutral.simplify(ctx, Rewrite.instantiate(state, binding.su, right))
                Matching.bind(ctx.classes, params, left, value, binding).iterator

              case App(_, _, _, _) =>
                for
                  fact <- ctx.atoms.iterator
                  binding_ <- Matching.bind(ctx.classes, params, cond, fact, binding)
                yield binding_

              case _ =>
                Iterator.empty
        bindings.flatMap(conditions(ctx, params, rest, _))

  // a condition holds if it simplifies to true, as a goal, at a positive position
  def holds(ctx: Context, cond: Expr): Boolean =
    copy(polarity = Some(true)).simplify(ctx, cond) == True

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
  //
  // the connectives carry the polarity of the position, flipped by a negation and in the antecedent of an implication,
  // the branches of a conditional that is a formula keep it, since it is monotone in them; everything else, e.g. the
  // test of a conditional, the sides of an equivalence, and the arguments of functions, is simplified at a neutral
  // position (see parts)
  def once(ctx: Context, expr: Expr): Expr =
    expr match
      case _: Var | _: Lit | True | False =>
        expr

      // strict in the antecedent: one that is false decides the implication
      case Imp(ant, suc) =>
        flipped.simplify(ctx.deny(suc), ant) match
          case False => True
          case ant_ =>
            val suc_ = simplify(ctx.assume(ant_), suc)
            structure(ctx, Imp(ant_, suc_))

      case And(phis) =>
        val phis_ = nary(ctx, phis, true)
        structure(ctx, And(phis_))

      case Or(phis) =>
        val phis_ = nary(ctx, phis, false)
        structure(ctx, Or(phis_))

      case Not(phi) =>
        val phi_ = flipped.simplify(ctx, phi)
        structure(ctx, Not(phi_))

      case Bind(quant, bound, body) =>
        val (bound_, re) = Subst.rename(bound, ctx.scope)
        val body_ = simplify(ctx.know(re(body)), re(body))
        structure(ctx, Bind(quant, bound_, body_))

      // strict in the test, which is neutral; the branches keep the polarity
      case Ite(test, left, right) if expr.typ == Sort.bool =>
        neutral.simplify(ctx, test) match
          case True  => simplify(ctx, left)
          case False => simplify(ctx, right)
          case test_ =>
            ite(ctx, test_, left, right)

      case _ =>
        neutral.parts(ctx, expr)

  // a conditional whose test is not decided, its branches simplified under the test and its negation; one branch if
  // the branches agree where the other one applies, e.g. ite(0 < i, i, 0) is i under 0 <= i, since i == 0 where
  // the test fails, and ite(0 < t, t - 1, -1) is t - 1
  def ite(ctx: Context, test: Expr, left: Expr, right: Expr): Expr =
    val yes = ctx.assume(test)
    val no = ctx.deny(test)
    val left_ = simplify(yes, left)
    val right_ = simplify(no, right)
    if no.implied(Eq(left_, right_))
    then left_
    else if yes.implied(Eq(left_, right_))
    then right_
    else Ite(test, left_, right_)

  // the simplifier at the opposite polarity, and at a neutral one
  def flipped: Simplify =
    copy(polarity = polarity.map(!_))

  def neutral: Simplify =
    if polarity.isEmpty then this else copy(polarity = None)

  // one step at a position that is no connective, at a neutral polarity (see once)
  def parts(ctx: Context, expr: Expr): Expr =
    expr match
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

      // strict in the test: a decided test selects its branch, the other is not simplified
      case Ite(test, left, right) =>
        simplify(ctx, test) match
          case True  => simplify(ctx, left)
          case False => simplify(ctx, right)
          case test_ =>
            ite(ctx, test_, left, right)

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

      // strict: a first half that contains the absorbing value, false in a conjunction, true in a disjunction, decides
      // the whole, the second half is not simplified
      case _ =>
        val (left, right) = phis.splitAt(phis.length / 2)
        val left_ = nary(extend(ctx, right, positive), left, positive)
        val absorbing = if positive then False else True
        if left_.contains(absorbing)
        then List(absorbing)
        else
          val right_ = nary(extend(ctx, left_, positive), right, positive)
          left_ ++ right_

  def extend(ctx: Context, phis: List[Expr], positive: Boolean): Context =
    if positive
    then ctx.assume(phis)
    else ctx.deny(phis)

object Simplify extends Transform:
  // a guard on the rounds, which end when the formula does not change
  val rounds = 64

  // the subterms of a term below applications, the term included
  def subterms(expr: Expr): List[Expr] =
    expr match
      case App(_, _, _, args) => expr :: args.flatMap(subterms)
      case _                  => List(expr)

  // the quantified axioms, of the new commands and those flushed before (`prefix`, e.g. a prelude in front of a
  // push), are taken as written (ideas/simplify.md, "Plan: the cheap simplifier"): a rewrite rule if they are one (see
  // Rule.axiom), a quantified fact for lookup otherwise, and kept as they are; the other axioms of the new commands are
  // simplified together into facts, which replace them where the last of them was, preceded by the declarations of the
  // constants that they introduce, in the context of the axioms flushed before; facts on constants that nothing else
  // mentions are dropped with the constants (see unconstrained), which preserves satisfiability, not the models, hence
  // only at the end of the input; the goals are simplified in the context of the facts; the other commands are kept
  // as they are
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val start = System.currentTimeMillis
    def quantified(phi: Expr) = phi match { case All(_, _) => true; case _ => false }
    val assumptions =
      for case Assert(Axiom, Nil, phi, _) <- prefix
      yield phi
    val axioms =
      for case Assert(Axiom, Nil, phi, _) <- cmds if !quantified(phi)
      yield phi
    val general =
      for case (Assert(Axiom, Nil, phi, attrs), index) <- (prefix ++ cmds).zipWithIndex if quantified(phi)
      yield (attrs.values[Any]("named").headOption.map(_.toString).getOrElse("axiom" + index), phi)
    val ruled =
      for (name, phi) <- general
      yield (phi, Rule.axiom(name, phi))
    val rules = Rules(state) ++ ruled.flatMap(_._2)
    val instances = Instances.empty
    val looked =
      ruled.collect { case (phi, None) => phi }.foldLeft(Context.empty.copy(instances = instances))(_.axiom(_))
    val outer = looked.assume(assumptions.filterNot(quantified))
    val (consts, simplified) = this.facts(config, state, rules, outer, axioms)

    // constants are dropped only at the end of the input, since any later command may mention them again, e.g. an
    // assertion after a check-sat that excludes the model found, as Boogie adds to find further errors
    val complete =
      last match
        case Some(Done) | Some(Exit) => true
        case _                       => false
    val declared =
      for case DeclareFun(fun, _) <- cmds if fun.formals.isEmpty
      yield fun
    val used =
      cmds.flatMap:
        case Assert(Axiom, Nil, _, _)   => Set()
        case Assert(_, _, phi, _)       => phi.funs
        case DefineFun(_, body, _)      => body.funs
        case _                          => Set()
    val (dropped, facts) =
      if complete
      then unconstrained((consts ++ declared).toSet -- used, simplified)
      else (Set[Fun](), simplified)

    val ctx = outer.assume(facts)
    val position = cmds.lastIndexWhere:
      case Assert(Axiom, Nil, phi, _) => !quantified(phi)
      case _                          => false

    val cmds_ =
      for (cmd, index) <- cmds.zipWithIndex
      yield cmd match
        case Assert(Axiom, Nil, phi, _) if quantified(phi) =>
          List(cmd)

        case Assert(Axiom, Nil, _, _) if index == position =>
          consts.filterNot(dropped).map(DeclareFun(_, Attrs.empty)) ++ facts.map(Assert(Axiom, Nil, _, Attrs.empty))

        case Assert(Axiom, Nil, _, _) =>
          Nil

        case DeclareFun(fun, _) if dropped.contains(fun) =>
          Nil

        case Assert(justify, params, phi, attrs) =>
          List(Assert(justify, params, simplify(config, state, rules, ctx, phi), attrs))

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
  def facts(config: Config, state: State, rules: Rules, ctx: Context, phis: List[Expr]): (List[Fun], List[Expr]) =
    simplify(config, state, rules, ctx, Not(And(phis))) match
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

  // the formula simplified in the context `ctx`, in rounds as long as they change it, at most `rounds`
  def simplify(config: Config, state: State, rules: Rules, ctx: Context, phi: Expr): Expr =
    simplify(Simplify(config, state, rules, Set(), Set(), Some(true)), ctx, phi, rounds)

  def simplify(simplifier: Simplify, ctx: Context, phi: Expr, budget: Int): Expr =
    if budget == 0
    then phi
    else
      val phi_ = simplifier.round(ctx, phi)
      if phi_ == phi
      then phi
      else simplify(simplifier, ctx, phi_, budget - 1)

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
  // its negation; a conditional is lifted over the equation if the equations of both branches are decided on their
  // own, e.g. ite(c, 1, 0) == 0 is ite(c, false, true), which is !c, but not otherwise, which would split the
  // equation into cases, each decided in a context of its own, the business of a prover (ideas/simplify.md); lambdas
  // are equal if their bodies are for all values of their variables, which are renamed apart; equations
  // on Int and Real that remain are those of polynomials, solved if possible (see Poly.eq)
  def decided(phi: Expr): Boolean =
    phi == True || phi == False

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

      case (Ite(test, a, b), d) if decided(Simplify.eq(a, d)) && decided(Simplify.eq(b, d)) =>
        Ite(test, Simplify.eq(a, d), Simplify.eq(b, d))

      case (d, Ite(test, a, b)) if decided(Simplify.eq(d, a)) && decided(Simplify.eq(d, b)) =>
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
        (Classes.kind(left), Classes.kind(right)) match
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

      // a polynomial whose coefficients and constant the divisor divides, e.g. (6 * x + 4 * y) div 2 is 3 * x + 2 * y
      case (_, Lit(n: BigInt, _)) if n != 0 && left.isArith =>
        val (const, monos) = Poly.from(Ints.ring, left)
        val divides = (const :: monos.map(_._1)).forall(k => k.den == 1 && k.num % n == 0)
        if divides
        then Poly(Ints.ring, Poly.normalize(Poly.scale((const, monos), Rational(1) / Rational(n))))
        else Ints.div(left, right)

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
