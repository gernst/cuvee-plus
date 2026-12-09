package cuvee.simplify.seqn

import util.Constraint
import util.Rational
import cuvee.core._
import cuvee.core.Expr.given
import cuvee.simplify.Classes
import cuvee.simplify.Clause
import cuvee.simplify.Comparison
import cuvee.simplify.Poly
import scala.math.Ordering.Implicits.seqOrdering

// the context of a fact: the facts that hold there, in normal form, by their theory: equations in classes, comparisons
// and equations of arithmetic in the simplex, other literals, and the nested sequents among the facts, which are
// quantified clauses; `solutions` are the equations of arithmetic solved for their greatest variable or constant,
// substituted inside arithmetic (see Simplify.solve); `conflict` records two facts outside the simplex that contradict
// each other; `scope` are the free variables of the facts, apart from which bound variables are renamed;
// `forwarding` keeps the instances of the clauses at the terms of the facts (see Forwarding, Simplifier.settle);
// a context is a persistent value, so the context of a part of a sequent shares its structure with its base (see
// ideas/simplify.md, "Parts, layers, and the context of a fact")
case class Context(
    classes: Classes,
    linear: Simplex[List[Expr]],
    literals: Set[Expr],
    clauses: Set[Seqn],
    solutions: Map[Expr, Expr],
    conflict: Boolean,
    scope: Set[Var],
    forwarding: Forwarding
):
  // the context in which the facts hold, of the sequent, hence of generation 0
  def assume(facts: List[Fact]): Context =
    assume(facts, 0)

  // the context in which the facts of a generation hold, closed if they retired roots of classes, with the instances
  // that they trigger
  def assume(facts: List[Fact], generation: Int): Context =
    val ctx = facts.foldLeft(this)(_.add(_))
    val closed =
      if ctx.classes.retired.length == classes.retired.length
      then ctx
      else ctx.close
    val merged = closed.merged(classes)
    val forwarding_ =
      closed.forwarding
        .assume(closed.classes, facts, generation)
        .merged(closed.classes, merged)
        .retry(Watch.signals(facts) ++ merged.map(Watch.Term(_)), closed.decides)
    closed.copy(forwarding = forwarding_)

  // whether the context decides a literal of an instance, a cheap lookup before it is simplified again (see
  // Forwarding.retry): the literal, or the test of a conditional, written over the roots, is implied or denied
  def decides(phi: Expr): Boolean =
    val atom =
      phi match
        case Ite(test, _, _) => test
        case _               => phi
    val normal =
      atom match
        case Not(inner) => cuvee.simplify.Simplify.not(normalize(inner))
        case _          => normalize(atom)
    implied(normal) || denied(normal)

  // the members of the classes that merged since `before`, whose roots it retired
  def merged(before: Classes): Set[Expr] =
    val retired = classes.retired.take(classes.retired.length - before.retired.length)
    val members =
      for
        root <- retired
        member <- classes.classOf(root)
      yield member
    members.toSet

  // the context that knows the terms of facts and of further literals, without the facts, e.g. those of a sequent
  // simplified in it; this context itself if they are known already, so that it stays the same object
  def know(facts: List[Fact], literals: List[Expr]): Context =
    val forwarding_ = forwarding.know(classes, facts, literals)
    if forwarding_ eq forwarding then this else copy(forwarding = forwarding_)

  // the context in which a formula holds, by its facts (see Seqn.facts), whose variables are fresh
  def assume(phi: Expr): Context =
    val (xs, facts) = Seqn.facts(scope, phi, false)
    copy(scope = scope ++ xs).assume(facts)

  // the context in which a formula fails
  def deny(phi: Expr): Context =
    assume(Not(phi))

  // the variables bound by a sequent, which enter the scope
  def bind(xs: List[Var]): Context =
    copy(scope = scope ++ xs)

  // a fact, whose free variables enter the scope
  def add(fact: Fact): Context =
    fact match
      case Fact.Literal(phi, _) =>
        copy(scope = scope ++ phi.free).include(phi)

      case Fact.Node(seqn, _) =>
        copy(scope = scope ++ seqn.formula.free, clauses = clauses + seqn)

  // a literal by its theory: an equation merges the classes of its sides, written over the roots of the classes (see
  // normalize), so that a chain of definitions is followed (see close); two different literals in one class
  // contradict each other, as does a disequation of terms in one class; a literal contradicts its negation and false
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
            val solutions_ =
              solutions ++ cuvee.simplify.Context.solution(left_, right_) ++ cuvee.simplify.Context.solution(right_, left_)
            ctx.copy(linear = constrain(List(lower, upper)), solutions = solutions_)

          case None =>
            ctx

      case Comparison(con) =>
        copy(linear = constrain(List(con))).fixed(phi)

      case Not(Eq(left, right)) =>
        val conflict_ = conflict || classes.equal(left, right) || literals.contains(Eq(left, right))
        copy(literals = literals + phi, conflict = conflict_)

      case Not(atom) =>
        val conflict_ = conflict || literals.contains(atom)
        copy(literals = literals + phi, conflict = conflict_)

      case _ =>
        val conflict_ = conflict || phi == False || literals.contains(Not(phi))
        copy(literals = literals + phi, conflict = conflict_)

  // the equation of the linear part of a comparison if its bounds meet, e.g. i = 100000 by i <= 100000 and 99999 < i
  // on Int, which the classes and the solutions then use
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
              case eq @ Eq(_, _) => include(eq)
              case _             => this

          case _ =>
            this

      case _ =>
        this

  // the simplex with constraints added, and the facts of arithmetic on their atoms (see Context.bounds)
  def constrain(cons: List[Constraint[List[Expr]]]): Simplex[List[Expr]] =
    linear.add(cons.flatMap(cuvee.simplify.Context.bounds) ++ cons)

  // whether the simplex implies a constraint, given the facts of arithmetic on its atoms
  def entails(con: Constraint[List[Expr]]): Boolean =
    linear.add(cuvee.simplify.Context.bounds(con)).implied(con)

  // the root of the class of a term, as which the context writes it
  def canon(expr: Expr): Expr =
    classes.find(expr)

  // the solution of a variable or constant of arithmetic, unless it has a literal value, which is its root
  def solution(expr: Expr): Option[Expr] =
    canon(expr) match
      case Lit(_, _) => None
      case root      => solutions.get(root)

  // a term written over the roots of the classes bottom-up, arithmetic in normal form again where a root replaced a
  // part of it
  def normalize(expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if args.nonEmpty =>
        val args_ =
          for arg <- args
          yield normalize(arg)
        val expr_ = App(fun, inst, typ, args_)
        if args_ != args && expr_.isArith
        then canon(cuvee.simplify.Simplify.arith(fun, inst, typ, args_))
        else canon(expr_)

      case _ =>
        canon(expr)

  // the classes of two terms merged, which contradicts the context if their roots are two different literals
  def merge(left: Expr, right: Expr): Context =
    val conflict_ = conflict || clash(classes.find(left), classes.find(right))
    copy(classes = classes.merge(left, right), conflict = conflict_)

  // the registered terms written over the roots again, each merged with what it becomes, until no term changes, so
  // that the facts are followed transitively, e.g. y = x + 1 and x = 3 give y the root 4; each merge reduces the
  // number of classes, so this terminates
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

  // whether a literal holds in the context, also if the context is inconsistent: an equation of terms of one class,
  // or of arithmetic that the simplex implies in both directions, a comparison that the simplex implies, a
  // disequation of arithmetic that the simplex implies in one direction, another literal by lookup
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
          literals.contains(phi)
    }

  // whether a literal fails in the context, also if the context is inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || implied(cuvee.simplify.Simplify.not(phi))

  // whether a nested sequent, as a fact, is among the facts
  def implied(seqn: Seqn): Boolean =
    inconsistent || clauses.contains(seqn)

  // checked once per context: a disequation of terms in one class is checked here, not at each merge
  lazy val inconsistent: Boolean =
    conflict || linear.inconsistent || literals.exists:
      case Not(Eq(left, right)) => classes.equal(left, right)
      case _                    => false

object Context:
  val empty =
    Context(Classes.empty, Simplex.empty, Set(), Set(), Map(), false, Set(), Forwarding.empty)
