package cuvee.simplify.seqn

import cuvee.Config
import cuvee.Debug
import cuvee.pipe.Transform
import cuvee.core._
import cuvee.simplify.Classes
import cuvee.simplify.Order
import cuvee.simplify.Poly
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

// a sequent being worked on (ideas/simplify.md, "The algorithm"): its bound variables, what is known in it, its units
// as they were added, in normal form, which it prints back (see Simplifier.print), and its nodes
case class Frame(xs: List[Var], theories: Theories, units: List[Fact.Literal], nodes: List[Fact.Node]):
  def closed: Boolean =
    theories.inconsistent || units.exists(_.phi == False)

// the simplifier of sequents (ideas/simplify.md, second generation): rules with conditions are tried while `depth` is
// positive, their conditions simplified at depth - 1, so that the cheap phase (depth 1) decides them by
// normalization, unconditional rules, and the theories, and the expensive phase (depth 3) by conditional rules, too;
// the frames that it opens get the instances of their rules if `instantiate`; `except` is a unit being printed,
// whose own solution is not substituted (see print)
case class Simplifier(config: Config, state: State, depth: Int, instantiate: Boolean, except: Option[Expr]):
  // a sequent simplified on top of `parent`: opened as a frame (units into the theories, nodes known with their
  // rules), its nodes simplified in rounds, printed, and simplified again if eliminating variables changed it
  def simplify(parent: Theories, seqn: Seqn): Seqn =
    Debug.count("seqn frame at depth " + depth)
    val frame = rounds(open(parent, seqn), Simplify.rounds)
    val printed = print(frame)
    Seqn.define(printed) match
      case Some(defined) if defined != seqn => simplify(parent, defined)
      case _                                => printed

  // the frame of a sequent (step 1): its variables renamed apart from the scope of the parent, the terms of its
  // literals known, its units added one after the other, each normalized in the theories of those before it (see
  // add), then its nodes known with their rules
  def open(parent: Theories, seqn: Seqn): Frame =
    val Seqn(xs, facts) = seqn
    val (xs_, re) = Subst.rename(xs, parent.scope)
    val renamed =
      for fact <- facts
      yield fact.subst(re)
    val known = parent.bind(xs_).know(Seqn(xs_, renamed).literals, 0)
    val empty = Frame(xs_, known, Nil, Nil)
    val added =
      renamed.foldLeft(empty): (frame, fact) =>
        fact match
          case Fact.Literal(phi, concl) => add(frame, phi, concl)
          case node: Fact.Node          => frame.copy(nodes = frame.nodes :+ node)
    val nodes =
      for node <- added.nodes
      yield node.seqn
    added.copy(theories = settle(added.theories.assume(Nil, nodes, 0, false)))

  // a literal added to a frame: normalized in its theories and taken apart into facts again; the units among them go
  // into the theories and are recorded, the nodes are recorded, known with their rules by the caller
  def add(frame: Frame, phi: Expr, concl: Boolean): Frame =
    if frame.closed
    then frame
    else
      val phi_ = simplify(frame.theories, phi)
      val (ys, facts) = Seqn.facts(frame.theories.scope, phi_, concl)
      val bound = frame.copy(xs = frame.xs ++ ys, theories = frame.theories.bind(ys))
      facts.foldLeft(bound): (frame, fact) =>
        fact match
          case unit @ Fact.Literal(psi, _) =>
            val theories_ = settle(frame.theories.assume(List(psi), Nil, 0, false))
            frame.copy(theories = theories_, units = frame.units :+ unit)

          case node: Fact.Node =>
            frame.copy(nodes = frame.nodes :+ node)

  // the nodes of a frame simplified in rounds (step 3), each in a frame of its own on top of the theories without its
  // own rules and lookup, until no node changes, at most `budget` rounds; a node that changes is replaced, its facts
  // added to the frame
  def rounds(frame: Frame, budget: Int): Frame =
    if frame.closed || budget == 0 || frame.nodes.isEmpty
    then frame
    else
      Debug.count("seqn round")
      val frame_ = frame.nodes.foldLeft(frame.copy(nodes = Nil))(step)
      if frame_.nodes == frame.nodes && frame_.units == frame.units
      then frame_
      else rounds(frame_, budget - 1)

  def step(frame: Frame, node: Fact.Node): Frame =
    if frame.closed
    then frame.copy(nodes = frame.nodes :+ node)
    else
      val parent = frame.theories.without(node.seqn)
      val (ys, facts) = this.node(parent, node)
      if facts == List(node)
      then frame.copy(nodes = frame.nodes :+ node)
      else
        Debug.count("seqn node changed")
        val replaced = frame.copy(xs = frame.xs ++ ys, theories = parent.bind(ys))
        facts.foldLeft(replaced): (frame, fact) =>
          fact match
            case Fact.Literal(psi, concl) =>
              add(frame, psi, concl)

            case node_ : Fact.Node =>
              val theories_ = settle(frame.theories.assume(Nil, List(node_.seqn), 0, false))
              frame.copy(theories = theories_, nodes = frame.nodes :+ node_)

  // a node simplified in a frame on top of `parent`, as facts of the parent: none if the parent knows it already, else
  // flattened by the laws of units and associativity (see Seqn.nested), with the variables that the parent binds
  def node(parent: Theories, fact: Fact.Node): (List[Var], List[Fact]) =
    val Fact.Node(seqn, concl) = fact
    val seqn_ = simplify(parent, seqn)
    if parent.implied(seqn_)
    then (Nil, Nil)
    else Seqn.nested(parent.scope, seqn_.xs, (Nil, seqn_.facts), concl)

  // the output of a frame (step 5): each unit printed from the theories (see unit), the nodes as they are; a frame
  // whose theories are inconsistent is closed
  def print(frame: Frame): Seqn =
    if frame.closed
    then Seqn(Nil, List(Fact.Literal(False, false)))
    else
      val (units, _) =
        frame.units.foldLeft((List[Fact](), frame.theories)): (printed, unit) =>
          val (facts, theories) = printed
          val (facts_, theories_) = this.unit(theories, unit)
          (facts ++ facts_, theories_)
      Seqn.normalize(frame.xs, units.distinct ++ frame.nodes)

  // a unit printed from the theories that hold it, never decided by them, since they hold the unit itself: an
  // equation as generators of its class, each side that is not the root, its arguments normalized, equal to the root;
  // another literal with its arguments normalized, dropped if the other units imply it (see Theories.redundant), and
  // then dropped from the theories in which the units after it are printed, so that of two units that imply each other
  // one is kept; its own solution is not substituted (see except)
  def unit(theories: Theories, unit: Fact.Literal): (List[Fact], Theories) =
    val Fact.Literal(phi, concl) = unit
    val printer = copy(except = Some(phi))
    phi match
      case Eq(left, right) =>
        val root = printer.simplify(theories, left)
        val sides =
          for side <- List(left, right)
          yield printer.once(theories, side)
        val eqs =
          for
            side <- sides.distinct
            if side != root
            eq = cuvee.simplify.Simplify.eq(side, root)
            if eq != True
          yield Fact.Literal(eq, concl)
        (eqs, theories)

      case _ =>
        val phi_ =
          phi match
            case Not(atom) => not(printer.once(theories, atom))
            case _         => printer.once(theories, phi)
        if phi_ == True || phi_ != False && theories.redundant(phi)
        then (Nil, theories.drop(phi))
        else
          val (_, facts) = Seqn.facts(theories.scope, phi_, concl)
          (facts, theories)

  // the theories with their fresh instances processed (ideas/simplify.md, "Instantiation, after resolution"): each
  // decided literal by literal (see derive), which makes further instances fresh at the terms of its units; this
  // terminates, since instances are made once and their generations are bounded
  def settle(theories: Theories): Theories =
    val fresh = theories.instances.fresh
    if !instantiate || fresh.isEmpty
    then theories
    else
      val cleared = theories.copy(instances = theories.instances.taken)
      val settled =
        fresh.foldLeft(cleared): (theories, pair) =>
          val (instance, generation) = pair
          derive(theories, instance, generation)
      settle(settled)

  // the theories with what an instance derives, a resolvent: its literals simplified in the theories, an instance with
  // a literal that fails holds and derives nothing, one whose literals all hold contradicts, one with a single literal
  // left derives its negation, whose unit facts are assumed, its quantified facts give rules and instances of their
  // own, its other facts, conditionals and clauses without variables, wait (see Instances.wait); one with more
  // literals left waits, its terms known at its generation, so that the instances at them can decide it, e.g.
  // LitInt(0) == 0 for 1 < LitInt(0)
  def derive(theories: Theories, instance: Seqn, generation: Int): Theories =
    Debug.count("seqn instance")
    val normal = copy(depth = Simplify.cheap, instantiate = false)
    val simplified =
      for fact <- instance.facts
      yield fact match
        case Fact.Literal(phi, concl) => Fact.Literal(normal.simplify(theories, phi), concl)
        case node: Fact.Node          => node
    val left =
      for
        fact <- simplified
        if fact != Fact.Literal(True, fact.concl)
      yield fact
    if left.exists(fact => fact == Fact.Literal(False, fact.concl))
    then theories
    else
      left match
        case Nil =>
          Debug.count("seqn instance conflict")
          theories.assume(List(False), Nil, generation, false)

        case List(Fact.Literal(phi, _)) if !Simplify.conditional(phi) =>
          val (xs, facts) = Seqn.facts(theories.scope, not(phi), false)
          val units =
            for
              case Fact.Literal(psi, _) <- facts
              if !Simplify.conditional(psi)
            yield psi
          val quantified =
            for
              case Fact.Node(seqn, _) <- facts
              if seqn.xs.nonEmpty
            yield seqn
          val waiting =
            for
              fact <- facts
              if !units.contains(fact.assumption)
              waits <- fact match
                case Fact.Node(seqn, _) if seqn.xs.isEmpty => List(seqn)
                case Fact.Node(_, _)                       => Nil
                case Fact.Literal(psi, _)                  => List(Seqn(Nil, List(Fact.Literal(not(psi), false))))
            yield waits
          Debug.count("seqn instance productive")
          val assumed = theories.bind(xs).assume(units, quantified, generation, false)
          waiting.foldLeft(assumed): (theories, waits) =>
            theories.copy(instances = theories.instances.wait(waits, generation))

        case _ =>
          val waits = Seqn(Nil, left)
          val instances_ = theories.instances.wait(waits, generation).know(theories.classes, waits.literals, generation, theories.scope)
          theories.copy(instances = instances_)

  // a formula inside a term, e.g. the test of a conditional, as the sequent of its goal
  def formula(theories: Theories, phi: Expr): Expr =
    Debug.count("seqn formula in a term")
    simplify(theories, Seqn.goal(phi)).formula

  // `expr` simplified in `theories`: simplified by its kind (see once), rewritten by a rule and simplified again, or
  // else written as the root of its class, and, if it is a formula, decided by the theories, which compare facts and
  // formulas in normal form, hence afterwards
  def simplify(theories: Theories, expr: Expr): Expr =
    val expr_ = once(theories, expr)
    rewrite(theories, expr_) match
      case Some(expr__) =>
        Debug.count("seqn rewrite at depth " + depth)
        simplify(theories, expr__)

      case None =>
        val root = theories.canon(expr_)
        if root.typ == Sort.bool && theories.implied(root) then True
        else if root.typ == Sort.bool && theories.denied(root) then False
        else root

  def simplify(theories: Theories, exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield simplify(theories, expr)

  // the instance of the right-hand side of the first rule whose left-hand side matches `expr` modulo the classes,
  // whose bindings are ordered as it requires, and whose conditions hold one level deeper, a rule with conditions
  // only while `depth` is positive; a rule that unfolds a definition only if its result is no larger than the term
  def rewrite(theories: Theories, expr: Expr): Option[Expr] =
    expr match
      case App(fun, _, _, args) =>
        val results =
          for
            rule <- theories.rules(fun).iterator
            if depth > 0 || rule.conds.isEmpty
            Binding(su, unfolded) <- Rule.bind(theories.classes, rule.params, rule.lhs.args, args, Binding(Map(), false))
            if rule.params.forall(su.contains)
            if rule.ordered.forall((x, y) => Order.less(su(x), su(y)))
            rhs = Rule.instantiate(state, su, rule.rhs)
            if !unfolded || Classes.size(rhs) <= Classes.size(expr)
            if rule.conds.forall(cond => holds(theories, Rule.instantiate(state, su, cond)))
          yield rhs
        results.nextOption()

      case _ =>
        None

  // a term of arithmetic, or an argument of a comparison or equation, with the solutions of the theories substituted
  // for its factors, which the helper of the arithmetic then normalizes, one level only
  def solve(theories: Theories, expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if expr.isArith =>
        App(fun, inst, typ, solve(theories, args))

      case _ =>
        theories.solution(expr, except).getOrElse(expr)

  def solve(theories: Theories, exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield solve(theories, expr)

  // the condition of a rule holds if it is simplified to true one level deeper
  def holds(theories: Theories, cond: Expr): Boolean =
    copy(depth = depth - 1).simplify(theories, cond) == True

  // one step by the kind of `expr`: its arguments are simplified first, in the context of their position, then the
  // helper of its kind builds the result in normal form; the logical connectives and quantifiers inside a term are a
  // sequent of their own (see formula); the test of ite, the guard of a case of a choice, and the condition of a case
  // of a match are facts in its branch or result; the variables of binders are renamed apart from the scope of the
  // theories, which write their terms below the binders, too; the combinators of trace equation systems are kept
  def once(theories: Theories, expr: Expr): Expr =
    expr match
      case _: Var | _: Lit | True | False =>
        expr

      case Imp(_, _) | And(_) | Or(_) | Bind(_, _, _) =>
        formula(theories, expr)

      case Not(phi) =>
        not(simplify(theories, phi))

      // a conditional lifted over the equation is out of normal form, its branches are simplified under its test
      case Eq(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        cuvee.simplify.Simplify.eq(left_, right_) match
          case lifted @ Ite(_, _, _) => once(theories, lifted)
          case eq                    => eq

      case Distinct(exprs) =>
        val exprs_ = simplify(theories, exprs)
        distinct(exprs_)

      case Ints.lt(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.lt(Ints.ring, poly(Ints.ring, left_, right_))

      case Reals.lt(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.lt(Reals.ring, poly(Reals.ring, left_, right_))

      case Ints.le(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.le(Ints.ring, poly(Ints.ring, left_, right_))

      case Reals.le(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.le(Reals.ring, poly(Reals.ring, left_, right_))

      // a > b is b < a, a >= b is b <= a
      case Ints.gt(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.lt(Ints.ring, poly(Ints.ring, right_, left_))

      case Reals.gt(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.lt(Reals.ring, poly(Reals.ring, right_, left_))

      case Ints.ge(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.le(Ints.ring, poly(Ints.ring, right_, left_))

      case Reals.ge(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        Poly.le(Reals.ring, poly(Reals.ring, right_, left_))

      case App(fun, inst, typ, args) if expr.isArith =>
        val args_ = solve(theories, simplify(theories, args))
        arith(fun, inst, typ, args_)

      case Ints.div(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        div(left_, right_)

      case Ints.mod(left, right) =>
        val left_ = solve(theories, simplify(theories, left))
        val right_ = solve(theories, simplify(theories, right))
        mod(left_, right_)

      // strict in the test: a decided test selects its branch, the other is not simplified, since its context is
      // inconsistent and would cost a full assumption (instances, their retries) for nothing
      case Ite(test, left, right) =>
        simplify(theories, test) match
          case True  => simplify(theories, left)
          case False => simplify(theories, right)
          case test_ =>
            val left_ = simplify(theories.assume(test_), left)
            val right_ = simplify(theories.deny(test_), right)
            Ite(test_, left_, right_)

      // a read of a lambda is its body, simplified again for the value of its variable; reads and writes of arrays are
      // otherwise left to the rules (see cuvee.simplify.Rules.arrays)
      case Select(base, index) =>
        val base_ = simplify(theories, base)
        val index_ = simplify(theories, index)
        base_ match
          case Lam(List(x), body, _) => simplify(theories, Subst.from(List(x), List(index_))(body))
          case _                     => Select(base_, index_)

      case Store(base, index, value) =>
        val base_ = simplify(theories, base)
        val index_ = simplify(theories, index)
        val value_ = simplify(theories, value)
        Store(base_, index_, value_)

      case Is(arg, fun) =>
        val arg_ = simplify(theories, arg)
        is(arg_, fun)

      case As(arg, typ) =>
        val arg_ = simplify(theories, arg)
        as(arg_, typ)

      case Diff(xs, arg) =>
        val arg_ = simplify(theories, arg)
        Diff(xs, arg_)

      case Old(arg) =>
        val arg_ = simplify(theories, arg)
        old(arg_)

      case Prop(op, args) =>
        val args_ = simplify(theories, args)
        Prop(op, args_)

      case Eps(updates) =>
        val updates_ =
          for update <- updates
          yield upd(theories, update)
        eps(expr.typ, updates_)

      case Lam(bound, body, typ) =>
        val (bound_, re) = Subst.rename(bound, theories.scope)
        val body_ = simplify(theories.bind(bound_), re(body))
        lam(bound_, body_, typ)

      case Let(bound, args, body) =>
        val args_ = simplify(theories, args)
        val (bound_, re) = Subst.rename(bound, theories.scope)
        val body_ = simplify(theories.bind(bound_), re(body))
        let(bound_, args_, body_)

      case Match(arg, cases) =>
        val arg_ = simplify(theories, arg)
        val cases_ =
          for cs <- cases
          yield case_(theories, cs)
        Match(arg_, cases_)

      // an application of a lambda is its body, simplified again for the values of its variables
      case App(fun, inst, typ, args) =>
        val args_ = simplify(theories, args)
        App(fun, inst, typ, args_) match
          case Apply(Lam(bound, body, _), args__) => simplify(theories, Subst.from(bound, args__)(body))
          case expr_                              => expr_

      // the combinators of trace equation systems and recursive functions
      case _ =>
        expr

  // a case of a choice, its guard simplified, and its result under the guard
  def upd(theories: Theories, upd: Upd): Upd =
    val Upd(cond, rhs) = upd
    val cond_ = simplify(theories, cond)
    val rhs_ = simplify(theories.assume(cond_), rhs)
    Upd(cond_, rhs_)

  // a case of a match, its condition simplified, and its body under the condition; the variables of its pattern keep
  // their names, unless the theories mention them
  def case_(theories: Theories, cs: Case): Case =
    val Case(pat, body, cond) = cs
    val (_, re) = Subst.rename(pat.free.toList, theories.scope)
    val pat_ = re(pat)
    val theories_ = theories.bind(pat_.free.toList)
    val cond_ = simplify(theories_, re(cond))
    val body_ = simplify(theories_.assume(cond_), re(body))
    Case(pat_, body_, cond_)

// the transform: the axioms of the prefix (e.g. a prelude in front of a push) and of the new commands, the quantified
// facts directly under the top-level conjunctions of their assertions, are rules and forward rules as written, never
// simplified, and printed as written; the rest of the assertions of the new commands is one sequent in refutation
// form, on top of the rest of the prefix; its output replaces them where the last of them was, preceded by the
// declarations of the constants that its prefix binds; each goal is a sequent of its own on top of that output
// (ideas/simplify.md, "Plan: axioms as written")
object Simplify extends Transform:
  // the depth of the conditions of rules in the cheap and in the expensive phase, and the bound on the rounds
  val cheap = 1
  val expensive = 3
  val rounds = 16

  // the bound on the generations of instances (see Instances), and on the case splits that a sequent tries
  val generations = 3
  val splits = 4

  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val start = System.currentTimeMillis
    val assumptions =
      for case Assert(Axiom, Nil, phi, _) <- prefix
      yield axioms(phi)
    val asserted =
      for case Assert(Axiom, Nil, phi, _) <- cmds
      yield axioms(phi)
    val position = cmds.lastIndexWhere:
      case Assert(Axiom, Nil, _, _) => true
      case _                        => false

    // the axioms and the rest of the prefix register their rules but not their terms (set of support)
    val instances = Instances.empty.copy(patterns = patterns(prefix ++ cmds), bound = generations)
    val empty = Theories.empty.copy(rules = Rules(state), instances = instances)
    val written = assumptions.flatMap(_._1) ++ asserted.flatMap(_._1)
    val axiomatized =
      written.foldLeft(empty): (theories, phi) =>
        val (xs, facts) = Seqn.facts(theories.scope, phi, false)
        val units =
          for case Fact.Literal(psi, _) <- facts
          yield psi
        val nodes =
          for case Fact.Node(seqn, _) <- facts
          yield seqn
        theories.bind(xs).assume(units, nodes, 0, true)
    val prelude =
      assumptions.flatMap(_._2).foldLeft(axiomatized): (theories, phi) =>
        val (xs, facts) = Seqn.facts(theories.scope, phi, false)
        val units =
          for case Fact.Literal(psi, _) <- facts
          yield psi
        val nodes =
          for case Fact.Node(seqn, _) <- facts
          yield seqn
        theories.bind(xs).assume(units, nodes, 0, false)
    val outer = prelude.copy(instances = prelude.instances.copy(support = true))
    val refutation = simplify(config, state, outer, Seqn.refutation(asserted.flatMap(_._2)))
    val (consts, facts) = summary(refutation)
    val theories = facts.foldLeft(outer)(_.assume(_))

    val cmds_ =
      for (cmd, index) <- cmds.zipWithIndex
      yield cmd match
        case Assert(Axiom, Nil, phi, _) =>
          val (axioms_, _) = axioms(phi)
          val kept =
            if axioms_ == List(phi)
            then List(cmd)
            else axioms_.map(Assert(Axiom, Nil, _, Attrs.empty))
          if index == position
          then kept ++ consts.map(DeclareFun(_, Attrs.empty)) ++ facts.map(Assert(Axiom, Nil, _, Attrs.empty))
          else kept

        case Assert(justify, params, phi, attrs) =>
          val goal = simplify(config, state, theories, Seqn.goal(phi))
          List(Assert(justify, params, goal.formula, attrs))

        case _ =>
          List(cmd)

    Debug.stats("seqn", System.currentTimeMillis - start)
    (cmds_.flatten, last)

  // the sequent simplified on top of `theories`: the cheap phase, then the expensive phase on its output, again as
  // long as the expensive phase changes it, at most `rounds` times, then case splits
  def simplify(config: Config, state: State, theories: Theories, seqn: Seqn): Seqn =
    val cheap = Simplifier(config, state, this.cheap, true, None)
    val expensive = cheap.copy(depth = this.expensive)
    simplify(cheap, expensive, theories, seqn, rounds)

  def simplify(cheap: Simplifier, expensive: Simplifier, theories: Theories, seqn: Seqn, budget: Int): Seqn =
    Debug.count("seqn phases")
    val seqn_ = cheap.simplify(theories, seqn)
    if seqn_.closed || budget == 0
    then seqn_
    else
      val seqn__ = expensive.simplify(theories, seqn_)
      if seqn__ != seqn_ && budget > 1
      then simplify(cheap, expensive, theories, seqn__, budget - 1)
      else split(cheap, theories, seqn__)

  // the sequent closed by a case split, if each case, a fact added, closes in the cheap phase (see Cases), the sequent
  // as it is otherwise, so that splits never make it larger
  def split(cheap: Simplifier, theories: Theories, seqn: Seqn): Seqn =
    if seqn.closed
    then seqn
    else
      val frame = cheap.open(theories, seqn)
      val proved =
        Cases.splits(frame.theories, seqn, splits).exists: cases =>
          cases.forall: phi =>
            val (ys, added) = Seqn.facts(frame.theories.scope, phi, false)
            Debug.count("seqn case")
            closes(cheap, theories, Seqn(seqn.xs ++ ys, added ++ seqn.facts), rounds)
      if proved
      then Seqn(Nil, List(Fact.Literal(False, false)))
      else seqn

  // whether the cheap phase closes a sequent, as long as it changes it, at most `budget` times; several, since the
  // terms at which nodes are instantiated may occur only after a round, e.g. the read a[t] of a write a[i := v][t]
  // once t != i
  def closes(cheap: Simplifier, theories: Theories, seqn: Seqn, budget: Int): Boolean =
    val seqn_ = cheap.simplify(theories, seqn)
    seqn_.closed || seqn_ != seqn && budget > 1 && closes(cheap, theories, seqn_, budget - 1)

  // whether a formula is a conditional, which counts as undecided (see Simplifier.derive)
  def conditional(phi: Expr): Boolean =
    phi match
      case Ite(_, _, _) => true
      case _            => false

  // the patterns of the quantified axioms among the commands, by the node that each one is (see
  // cuvee.simplify.Forward.patterns)
  def patterns(cmds: List[Cmd]): Map[Seqn, List[List[Expr]]] =
    val pairs =
      for
        (phi, patterns) <- cuvee.simplify.Forward.patterns(cmds).toList
        case (Nil, List(Fact.Node(node, _))) <- List(Seqn.facts(Set(), phi, false))
      yield node -> patterns
    pairs.toMap

  // the axioms of an assertion, the quantified facts directly under its top-level conjunctions, and the rest, which
  // belongs to the sequent: whatever an assertion states under a negation or under a connective other than
  // conjunction, e.g. the hypotheses of a negated goal or the quantified facts that hold under a condition, is no axiom
  def axioms(phi: Expr): (List[Expr], List[Expr]) =
    phi match
      case True =>
        (Nil, Nil)

      case And(phis) =>
        val parts = phis.map(axioms)
        (parts.flatMap(_._1), parts.flatMap(_._2))

      case All(_, _) =>
        (List(phi), Nil)

      case _ =>
        (Nil, List(phi))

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
