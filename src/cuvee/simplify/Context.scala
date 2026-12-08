package cuvee.simplify

import util.Constraint
import util.Linear
import util.Rational
import util.Simplex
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
// the variables of a binder are renamed before the context enters it, since it writes its terms there, too
case class Context(
    classes: Classes,
    linear: Simplex[List[Expr]],
    literals: Set[Expr],
    quantified: Set[Expr],
    solutions: Map[Expr, Expr],
    conflict: Boolean,
    scope: Set[Var]
):
  // the context in which `phis` hold: their conjuncts are facts, except true; closed if they retired roots
  def assume(phis: List[Expr]): Context =
    val ctx = phis.flatMap(And.flattenStrong).foldLeft(this)(_.add(_))
    if ctx.classes.retired.length == classes.retired.length
    then ctx
    else ctx.close

  def assume(phi: Expr): Context =
    assume(List(phi))

  // the context in which `phis` fail: the negations of their disjuncts are facts (see Simplify.not), except that of
  // false
  def deny(phis: List[Expr]): Context =
    assume(phis.flatMap(Or.flattenStrong).map(Simplify.not))

  def deny(phi: Expr): Context =
    deny(List(phi))

  // a fact, whose free variables enter the scope (see Simplify.once)
  def add(phi: Expr): Context =
    copy(scope = scope ++ phi.free).include(phi)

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
  val empty =
    Context(Classes.empty, Simplex.empty, Set(), Set(), Map(), false, Set())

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
