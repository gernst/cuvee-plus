package cuvee.simplify

import util.Constraint
import util.Linear
import util.Rational
import util.Simplex
import cuvee.Debug
import cuvee.core._
import cuvee.core.Expr.given
import scala.math.Ordering.Implicits.seqOrdering

// the context of a position in a formula, the facts that hold there, formulas in normal form (see Simplify), grouped
// by their theory, in the order in which a clause lists them (see Clause.group): equations in classes, comparisons and
// equations of arithmetic as linear constraints in a simplex, other literals, and quantified formulas, e.g. nested
// clauses among the antecedents and negated alternatives among the succedents, both looked up as they are;
// `solutions` are the equations of arithmetic in solved form x = t by their variable or constant x, whose solution
// the simplifier substitutes for x inside arithmetic (see Simplify.solve); `conflict` records whether two facts
// outside the simplex contradict each other, checked as each fact is added, except a disequation of terms that a
// later merge puts into one class (see inconsistent); `scope` are the free variables of the facts, apart from which
// the variables of a binder are renamed before the context enters it, since it writes its terms there, too;
// `instances` keep the context closed under the instances of its quantified facts (see instantiate)
case class Context(
    classes: Classes,
    linear: Simplex[List[Expr]],
    literals: Set[Expr],
    quantified: Set[Expr],
    solutions: Map[Expr, Expr],
    conflict: Boolean,
    scope: Set[Var],
    instances: Instances
):
  // the context in which `phis` hold: their conjuncts are facts, except true, with the instances that they trigger,
  // and those instances made before whose premises hold now (see instantiate)
  def assume(phis: List[Expr]): Context =
    admit(phis.flatMap(And.flattenStrong), 0).retry

  def assume(phi: Expr): Context =
    assume(List(phi))

  // the context in which `phis` fail: the negations of their disjuncts are facts (see Simplify.not), except that of
  // false
  def deny(phis: List[Expr]): Context =
    assume(phis.flatMap(Or.flattenStrong).map(Simplify.not))

  def deny(phi: Expr): Context =
    deny(List(phi))

  // the context that knows the terms of `phis` without facts about them, e.g. those of a formula simplified in it, at
  // which its quantified facts are instantiated (see instantiate)
  def know(phis: List[Expr]): Context =
    instantiate(Context.terms(phis), Nil, 0).retry

  def know(phi: Expr): Context =
    know(List(phi))

  // facts of a generation, 0 for those of the formula, and for an instance one more than the terms that triggered it,
  // all of them first, so that the instances that they trigger find the others as premises; closed if they retired
  // roots
  def admit(facts: List[Expr], generation: Int): Context =
    val ctx = facts.foldLeft(this)(_.add(_))
    val closed =
      if ctx.classes.retired.length == classes.retired.length
      then ctx
      else ctx.close
    val rules =
      for
        phi <- facts
        rule <- Forward.from(instances.patterns, phi)
      yield rule
    closed.instantiate(Context.terms(facts), rules, generation)

  // a fact, whose free variables enter the scope (see Simplify.once)
  def add(phi: Expr): Context =
    copy(scope = scope ++ phi.free).include(phi)

  // the context closed again under the instances of its quantified facts, given the terms and rules that became known
  // in a generation: the rules at the new terms, and the new rules at all known terms, the other triggers of a rule
  // at the known terms, so that each instance is made once, when the last of its terms or its rule becomes known;
  // terms of the bound trigger no instances; facts that merge classes later do not trigger the rules again, which the
  // rounds of the simplifier make up for
  def instantiate(terms: List[App], rules: List[Forward], generation: Int): Context =
    if generation >= instances.bound
    then this
    else
      val terms_ =
        for
          term <- terms
          if !instances.known(term)
        yield term
      val instances_ = instances.register(terms_, generation).register(rules)
      val ctx = copy(instances = instances_)

      val byTerms =
        for
          term <- terms_
          rule <- instances_.rulesOf(term.fun)
          case (App(fun, _, _, _), position) <- rule.triggers.zipWithIndex
          if fun == term.fun
          candidates = instances_.candidates(rule.triggers).updated(position, List((term, generation)))
          found <- Forward.instances(ctx.classes, rule, candidates)
        yield found
      val byRules =
        for
          rule <- rules
          found <- Forward.instances(ctx.classes, rule, instances_.candidates(rule.triggers))
        yield found

      (byTerms ++ byRules).distinct.foldLeft(ctx): (ctx, pair) =>
        val (instance, generation_) = pair
        if generation_ > ctx.instances.bound || ctx.instances.made.contains(instance)
        then ctx
        else
          Debug.count("simplify instances")
          val made = ctx.instances.made + instance
          ctx.copy(instances = ctx.instances.copy(made = made)).derive(instance, generation_)

  // the instances whose premises did not hold, derived again, once per batch of facts
  def retry: Context =
    val pending = instances.pending
    val ctx = copy(instances = instances.copy(pending = Nil))
    pending.foldLeft(ctx): (ctx, pair) =>
      val (instance, generation) = pair
      ctx.derive(instance, generation)

  // the facts of an instance, decided by lookup, since the context cannot simplify: its conjuncts, the conclusion of
  // an implication whose premises hold, the other side of an equivalence one side of which holds, the alternative of
  // a disjunction that the others leave, false if they leave none, the branch of a conditional whose test is decided,
  // negations moved inwards, written over the roots of the classes, unless they are implied; the instance is pending
  // otherwise, until a later batch of facts decides it (see retry)
  def derive(phi: Expr, generation: Int): Context =
    phi match
      case And(phis) =>
        phis.foldLeft(this)((ctx, psi) => ctx.derive(psi, generation))

      case Imp(ant, suc) =>
        if holds(ant) then derive(suc, generation) else pending(phi, generation)

      case Eqv(left, right) =>
        if holds(left) then derive(right, generation)
        else if holds(right) then derive(left, generation)
        else pending(phi, generation)

      case Eq(left, right) if left.typ == Sort.bool =>
        if holds(left) then derive(right, generation)
        else if holds(right) then derive(left, generation)
        else pending(phi, generation)

      case Or(phis) =>
        val open =
          for
            psi <- phis
            if !denied(literal(psi))
          yield psi
        open match
          case Nil       => admit(List(False), generation)
          case List(psi) => derive(psi, generation)
          case _         => pending(phi, generation)

      case Ite(test, left, right) =>
        if holds(test) then derive(left, generation)
        else if denied(literal(test)) then derive(right, generation)
        else pending(phi, generation)

      case Not(And(phis)) =>
        derive(Or(phis.map(Simplify.not)), generation)

      case Not(Or(phis)) =>
        derive(And(phis.map(Simplify.not)), generation)

      case Not(Imp(ant, suc)) =>
        derive(And(List(ant, Simplify.not(suc))), generation)

      case _ =>
        val phi_ = literal(phi)
        if implied(phi_) then this else admit(List(phi_), generation)

  // an instance that is not decided yet
  def pending(phi: Expr, generation: Int): Context =
    copy(instances = instances.copy(pending = (phi, generation) :: instances.pending))

  // whether the conjuncts of a formula are implied (see literal)
  def holds(phi: Expr): Boolean =
    And.flatten(phi).forall(psi => implied(literal(psi)))

  // a literal written over the roots of the classes, a negated comparison as the comparison of the other direction
  // (see Simplify.not), as the facts are
  def literal(phi: Expr): Expr =
    phi match
      case Not(atom) => Simplify.not(normalize(atom))
      case _         => normalize(phi)

  // a fact by its theory: an equation merges the classes of its sides, written over the roots of the classes (see
  // normalize), so that a chain of definitions is followed, e.g. x = 3 and y = x + 1 give y the root 4 (see close); two
  // different literals in one class contradict each other, as does a disequation of terms in one class; a literal
  // contradicts its negation and false
  def include(phi: Expr): Context =
    phi match
      case Eq(left, right) =>
        val left_ = normalize(left)
        val right_ = normalize(right)
        val ctx = merge(left_, right_)
        Ring(left.typ) match
          case Some(ring) =>
            val lower = Poly.constraint(ring, left, right, false)
            val upper = Poly.constraint(ring, right, left, false)
            val solutions_ = solutions ++ Context.solution(left_, right_) ++ Context.solution(right_, left_)
            ctx.copy(linear = constrain(List(lower, upper)), solutions = solutions_)

          case None =>
            ctx

      case Comparison(con) =>
        copy(linear = constrain(List(con))).fixed(phi)

      case Not(Eq(left, right)) =>
        val conflict_ = conflict || classes.equal(left, right) || literals.contains(Eq(left, right))
        copy(literals = literals + phi, conflict = conflict_)

      case Not(atom) if Clause.isAtomic(atom) =>
        val conflict_ = conflict || literals.contains(atom)
        copy(literals = literals + phi, conflict = conflict_)

      case _ if Clause.isAtomic(phi) =>
        val conflict_ = conflict || phi == False || literals.contains(Not(phi))
        copy(literals = literals + phi, conflict = conflict_)

      case _ =>
        copy(quantified = quantified + phi)

  // the equation of the linear part of a comparison if its bounds meet, e.g. i = 100000 by i <= 100000 and 99999 < i
  // on Int, or i = 2 * n by i <= 2 * n and 2 * n <= i, which the classes and the solutions then use
  def fixed(phi: Expr): Context =
    phi match
      case Comparison(con) if con.form.coeffs.nonEmpty =>
        val (lin, negated) = Simplex.linear(con.form)
        linear.bounds(lin) match
          case (Some(lower), Some(upper)) if lower == upper && lower.d.isZero =>
            val value = if negated then -lower.c else lower.c
            val ring = Ring(lin.keys.head.head.typ).get
            val monos =
              for (factors, coeff) <- con.form.coeffs.toList
              yield (coeff, factors)
            Poly.eq(ring, Poly.normalize((-value, monos))) match
              case eq @ Eq(_, _) => add(eq)
              case _             => this

          case _ =>
            this

      case _ =>
        this

  // the simplex with constraints added, and the facts of arithmetic on their atoms (see Context.bounds)
  def constrain(cons: List[Constraint[List[Expr]]]): Simplex[List[Expr]] =
    linear.add(cons.flatMap(Context.bounds) ++ cons)

  // whether the simplex implies a constraint, given the facts of arithmetic on its atoms
  def entails(con: Constraint[List[Expr]]): Boolean =
    linear.add(Context.bounds(con)).implied(con)

  // the root of the class of a term, as which the context writes it
  def canon(expr: Expr): Expr =
    classes.find(expr)

  // the solution of a variable or constant of arithmetic, unless it has a literal value, which is its root
  def solution(expr: Expr): Option[Expr] =
    canon(expr) match
      case Lit(_, _) => None
      case root      => solutions.get(root)

  // a term written over the roots of the classes bottom-up, arithmetic in normal form again where a root replaced a
  // part of it (see Simplify.arith)
  def normalize(expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if args.nonEmpty =>
        val args_ =
          for arg <- args
          yield normalize(arg)
        val expr_ = App(fun, inst, typ, args_)
        if args_ != args && expr_.isArith
        then canon(Simplify.arith(fun, inst, typ, args_))
        else canon(expr_)

      case _ =>
        canon(expr)

  // the classes of two terms merged, which contradicts the context if their roots are two different literals
  def merge(left: Expr, right: Expr): Context =
    val conflict_ = conflict || clash(classes.find(left), classes.find(right))
    copy(classes = classes.merge(left, right), conflict = conflict_)

  // the registered terms written over the roots again (see normalize), each merged with what it becomes, until no
  // term changes, so that the facts are followed transitively, whatever their order, e.g. y = x + 1 and x = 3 give
  // y the root 4; each merge reduces the number of classes, so this terminates
  def close: Context =
    val changed =
      for
        expr <- classes.parent.keys.toList
        expr_ = normalize(expr)
        if !classes.equal(expr, expr_)
      yield (expr, expr_)

    if changed.isEmpty
    then this
    else changed.foldLeft(this)((ctx, pair) => ctx.merge(pair._1, pair._2)).close

  // whether two classes that are merged have different literals as their roots
  def clash(left: Expr, right: Expr): Boolean =
    (left, right) match
      case (Lit(_, _), Lit(_, _)) => left != right
      case _                      => false

  // whether `phi` holds in the context, also if the context is inconsistent: an equation of terms of one class, or of
  // arithmetic that the simplex implies in both directions, a comparison that the simplex implies, a disequation of
  // arithmetic that the simplex implies in one direction, another formula by lookup
  def implied(phi: Expr): Boolean =
    inconsistent || {
      phi match
        case True =>
          true

        case Eq(left, right) =>
          classes.equal(left, right) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, false))
                && entails(Poly.constraint(ring, right, left, false))

              case None =>
                false
          }

        case Not(Eq(left, right)) =>
          literals.contains(phi) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, true))
                || entails(Poly.constraint(ring, right, left, true))

              case None =>
                false
          }

        case Comparison(con) =>
          entails(con)

        case _ =>
          literals.contains(phi) || quantified.contains(phi)
    }

  // whether `phi` fails in the context, also if the context is inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || implied(Simplify.not(phi))

  // checked once per context: a disequation of terms in one class is checked here, not at each merge
  lazy val inconsistent: Boolean =
    conflict || linear.inconsistent || literals.exists:
      case Not(Eq(left, right)) => classes.equal(left, right)
      case _                    => false

object Context:
  // the applications that formulas mention outside quantifiers, at which the triggers of forward rules match
  def terms(phis: List[Expr]): List[App] =
    val terms =
      for
        phi <- phis
        case term @ App(_, _, _, args) <- Simplify.subterms(phi)
        if args.nonEmpty
      yield term
    terms.distinct

  val empty =
    Context(Classes.empty, Simplex.empty, Set(), Set(), Map(), false, Set(), Instances.empty)

  // the facts of arithmetic on the atoms of a constraint that the simplex does not know, since it takes products and
  // remainders for atoms of their own: 0 <= a mod n <= |n| - 1 for a literal n, and 0 <= x * x, also x <= x * x and
  // -x <= x * x on Int, as x * (x - 1) and x * (x + 1) are products of neighbours, one of which is even, not negative
  def bounds(con: Constraint[List[Expr]]): List[Constraint[List[Expr]]] =
    con.form.coeffs.keys.toList.flatMap:
      case factors @ List(Ints.mod(_, Lit(n: BigInt, _))) if n != 0 =>
        List(
          Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false),
          Constraint(Linear(Rational(n.abs - 1), Map(factors -> Rational(-1))), false)
        )

      case factors @ List(x, y) if x == y && x.typ == Sort.int =>
        List(
          Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false),
          Constraint(Linear(Rational(0), Map(factors -> Rational(1), List(x) -> Rational(-1))), false),
          Constraint(Linear(Rational(0), Map(factors -> Rational(1), List(x) -> Rational(1))), false)
        )

      case factors @ List(x, y) if x == y =>
        List(Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false))

      case _ =>
        Nil

  // the equation x = t as a solution of x, a variable or constant, by a term of arithmetic whose factors are less than
  // x (see Order), as Poly.eq solves an equation for its greatest variable, so that substituting solutions replaces
  // terms by lesser ones, which terminates, rather than solutions in terms of each other in turn
  def solution(x: Expr, t: Expr): Option[(Expr, Expr)] =
    Ring(x.typ) match
      case Some(ring) if Classes.rank(x) == 1 && t.isArith =>
        val (_, monos) = Poly.read(ring, t)
        if monos.forall((_, factors) => factors.forall(Order.less(_, x)))
        then Some(x -> t)
        else None

      case _ =>
        None

// the linear constraint of a comparison in normal form (see Poly.constraint)
object Comparison:
  def unapply(phi: Expr): Option[Constraint[List[Expr]]] =
    phi match
      case Ints.lt(left, right)  => Some(Poly.constraint(Ints.ring, left, right, true))
      case Ints.le(left, right)  => Some(Poly.constraint(Ints.ring, left, right, false))
      case Reals.lt(left, right) => Some(Poly.constraint(Reals.ring, left, right, true))
      case Reals.le(left, right) => Some(Poly.constraint(Reals.ring, left, right, false))
      case _                     => None
