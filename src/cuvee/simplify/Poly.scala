package cuvee.simplify

import util.Constraint
import util.Linear
import util.Rational
import cuvee.core._
import cuvee.core.Expr.given
import scala.math.Ordering.Implicits.seqOrdering

// a monomial, its coefficient and its factors, and a polynomial, its constant and its monomials (see object Poly)
type Mono = (Rational, List[Expr])
type Poly = (Rational, List[Mono])

// polynomials with rational coefficients over the terms that are no arithmetic, their factors: the view of arithmetic
// terms in normal form (see unapply, read) and the means to build that normal form (see from, normalize, apply); a
// polynomial is its constant and its monomials, a monomial its coefficient and its factors; there is no class of
// polynomials, since they exist only while a term is built or read, and their sort is that of the term, its ring
object Poly:
  // the ring and the polynomial of an arithmetic term in normal form (see read), inverse to apply; the view matches only
  // at the operators of arithmetic (Expr.isArith), never at a variable, a literal, or another application, which would
  // become a polynomial of a single factor, be built back into the same term, and match again without end
  def unapply(expr: Expr): Option[(Ring, Poly)] =
    Ring(expr.typ) match
      case Some(ring) if expr.isArith =>
        Some((ring, read(ring, expr)))

      case _ =>
        None

  val zero: Poly =
    (Rational(0), Nil)

  def const(n: Rational): Poly =
    (n, Nil)

  def factor(expr: Expr): Poly =
    (Rational(0), List((Rational(1), List(expr))))

  def negate(poly: Poly): Poly =
    val (const, monos) = poly
    (-const, monos.map((coeff, factors) => (-coeff, factors)))

  def plus(poly: Poly, that: Poly): Poly =
    (poly._1 + that._1, poly._2 ++ that._2)

  def minus(poly: Poly, that: Poly): Poly =
    plus(poly, negate(that))

  def scale(poly: Poly, r: Rational): Poly =
    val (const, monos) = poly
    (const * r, monos.map((coeff, factors) => (coeff * r, factors)))

  // multiplied out: (c + ms) * (d + ns) = c * d + ms * d + c * ns + ms * ns
  def times(poly: Poly, that: Poly): Poly =
    val (c, ms) = poly
    val (d, ns) = that
    val products =
      for (k, fs) <- ms; (l, gs) <- ns
      yield (k * l, fs ++ gs)
    (c * d, ms.map((k, fs) => (k * d, fs)) ++ ns.map((l, gs) => (c * l, gs)) ++ products)

  // the polynomial of a term of sort Int or Real, not normalized, by its sums, differences, negations, products, and
  // literals; on Real, a division by a nonzero literal is the multiplication by its inverse; the other subterms are
  // factors as they are
  def from(ring: Ring, expr: Expr): Poly =
    expr match
      case ring.num(n: BigInt)     => const(Rational(n))
      case ring.num(n: Rational)   => const(n)
      case ring.uminus(arg)        => negate(from(ring, arg))
      case ring.plus(args)         => args.map(from(ring, _)).foldLeft(zero)(plus)
      case ring.minus(left, right) => minus(from(ring, left), from(ring, right))
      case ring.times(args)        => args.map(from(ring, _)).foldLeft(const(Rational(1)))(times)

      case Reals.div(left, Lit(r: Rational, _)) if ring.typ == Sort.real && !r.isZero =>
        scale(from(ring, left), Rational(1) / r)

      case _ =>
        factor(expr)

  // the normal form: the factors of each monomial in the order of terms (see Expr.structural), monomials with the
  // same factors merged, those with coefficient 0 dropped, and the monomials in the order of their factors; its term
  // (see apply) is read back into the same polynomial by read
  def normalize(poly: Poly): Poly =
    val (const, monos) = poly
    val sorted = monos.map((coeff, factors) => (coeff, factors.sorted))
    val coeffs = sorted.groupMapReduce(_._2)(_._1)(_ + _)
    val nonzero = coeffs.toList.collect { case (factors, coeff) if !coeff.isZero => (coeff, factors) }
    (const, nonzero.sortBy(_._2))

  // the sides of a comparison with positive summands only, 0 < poly as left < right: the monomials with negative
  // coefficients, negated, on the left, those with positive ones on the right, e.g. x + 1 < 2 * y for 2 * y - x - 1; the
  // constant on the side where it is positive, or on the side that has no monomials, so that a bound reads as one,
  // e.g. x < 5 for 5 - x and -6 <= y for y + 6
  def partition(poly: Poly): (Poly, Poly) =
    val (const, monos) = poly
    val (negative, positive) = monos.partition(_._1.isNegative)
    val left = negative.map((coeff, factors) => (-coeff, factors))
    val right = positive
    if right.isEmpty then ((Rational(0), left), (const, Nil))
    else if left.isEmpty then ((-const, Nil), (Rational(0), right))
    else if const.isNegative then ((-const, left), (Rational(0), right))
    else ((Rational(0), left), (const, right))

  // on Int, the common divisor of the coefficients, 1 if there is none or the ring is Real
  def divisor(ring: Ring, poly: Poly): BigInt =
    val (_, monos) = poly
    if ring.typ == Sort.int
    then monos.map(_._1.num).foldLeft(BigInt(0))(_ gcd _)
    else BigInt(1)

  // the polynomial divided by `g`, its constant rounded down, which keeps 0 <= poly on Int
  def divide(poly: Poly, g: BigInt): Poly =
    val (const, monos) = poly
    (Rational(floor(const / Rational(g))), monos.map((coeff, factors) => (coeff / Rational(g), factors)))

  def floor(r: Rational): BigInt =
    if r.num >= 0 then r.num / r.den else -((-r.num + r.den - 1) / r.den)

  // 0 < poly in normal form: decided if the polynomial is constant, otherwise the sides of partition; on Int, 0 < p is
  // 0 <= p - 1, as which it is written if the coefficients have a common divisor, so that the bound is tightened (see
  // le), and, for readability, a < b + c is a <= b + c - 1 for a constant c > 0, which then is on the side where le
  // does not reduce it again
  def lt(ring: Ring, poly: Poly): Expr =
    poly match
      case (const, Nil) =>
        if const.isPositive then True else False

      case (const, monos) if divisor(ring, poly) > 1 =>
        le(ring, (const - Rational(1), monos))

      case _ =>
        partition(poly) match
          case (left, (const, monos)) if ring.typ == Sort.int && const.isPositive =>
            Ints.le(Poly(ring, left), Poly(ring, (const - Rational(1), monos)))

          case (left, right) if ring.typ == Sort.int =>
            Ints.lt(Poly(ring, left), Poly(ring, right))

          case (left, right) =>
            Reals.lt(Poly(ring, left), Poly(ring, right))

  // 0 <= poly likewise; on Int, divided by the common divisor of the coefficients, e.g. 0 <= 2 * y + 13 is
  // -6 <= y, and a + c <= b is a + c - 1 < b for a constant c > 0
  def le(ring: Ring, poly: Poly): Expr =
    poly match
      case (const, Nil) =>
        if const.isNegative then False else True

      case _ if divisor(ring, poly) > 1 =>
        le(ring, divide(poly, divisor(ring, poly)))

      case _ =>
        partition(poly) match
          case ((const, monos), right) if ring.typ == Sort.int && const.isPositive =>
            Ints.lt(Poly(ring, (const - Rational(1), monos)), Poly(ring, right))

          case (left, right) if ring.typ == Sort.int =>
            Ints.le(Poly(ring, left), Poly(ring, right))

          case (left, right) =>
            Reals.le(Poly(ring, left), Poly(ring, right))

  // 0 = poly: decided if the polynomial is constant; solved for the greatest factor that is a monomial of coefficient
  // 1 or -1 and no part of another monomial, by its rank (see Classes.rank) and then by the order of terms (see Order),
  // e.g. x = 2 * y - 1 for 2 * y - x - 1, which reads as the value of x and lets the classes write x as that value
  // (see Classes.orient), and a[k] = x + 1 for a[k] - x - 1, rather than x = a[k] - 1, which would carry the read
  // into arithmetic; otherwise the sides of partition, e.g.
  // 2 * x = 3 * y, whose orientation is not decided here (see Simplify.orient); on Int, divided by the common divisor
  // of the coefficients, false if it does not divide the constant
  def eq(ring: Ring, poly: Poly): Expr =
    val (const, monos) = poly
    val g = divisor(ring, poly)
    if g > 1
    then
      if (const / Rational(g)).den == 1
      then eq(ring, divide(poly, g))
      else False
    else solve(ring, poly)

  def solve(ring: Ring, poly: Poly): Expr =
    val (const, monos) = poly
    val solvable =
      for
        case mono @ (coeff, List(x)) <- monos
        if coeff == Rational(1) || coeff == Rational(-1)
        if !monos.exists((_, factors) => mono._2 != factors && factors.exists(occurs(x, _)))
      yield mono

    (monos, solvable) match
      case (Nil, _) =>
        if const.isZero then True else False

      case (_, Nil) =>
        val (left, right) = partition(poly)
        Eq(Poly(ring, left), Poly(ring, right))

      case _ =>
        val rank = solvable.map((_, factors) => Classes.rank(factors.head)).max
        val preferred = solvable.filter((_, factors) => Classes.rank(factors.head) == rank)
        val (coeff, factors) = preferred.maxBy(_._2.head)(Order.ordering)
        val rest = (const, monos.filter(_ != (coeff, factors)))
        Eq(factors.head, Poly(ring, scale(rest, -coeff)))

  // whether `x` occurs in `expr`, below applications
  def occurs(x: Expr, expr: Expr): Boolean =
    expr == x || {
      expr match
        case App(_, _, _, args) => args.exists(occurs(x, _))
        case _                  => false
    }

  // the term of a polynomial as it would be written: the monomials with positive coefficients in their order and a
  // positive constant added, then the others and a negative constant subtracted, e.g. x + z - 2 * y - 3, or the first
  // of them negated if there are no positive ones, e.g. -x - 3
  def apply(ring: Ring, poly: Poly): Expr =
    val (const, monos) = poly
    val (negative, positive) = monos.partition(_._1.isNegative)
    val added =
      positive.map(Mono(ring, _)) ++ (if const.isPositive then List(ring.lit(const)) else Nil)
    val subtracted =
      negative.map((coeff, factors) => Mono(ring, (-coeff, factors))) ++ (if const.isNegative then List(ring.lit(-const)) else Nil)

    (added, subtracted) match
      case (_, Nil) if added.nonEmpty  => ring.plus(added)
      case _ if monos.isEmpty          => ring.lit(const)
      case (Nil, _)                    => ring.minus(Mono(ring, negative.head) :: subtracted.tail)
      case _                           => ring.minus(ring.plus(added) :: subtracted)

  // the polynomial of a term in normal form, i.e. the term of a normalized polynomial (see normalize, apply), read off
  // without normalizing, its monomials in the order of the term: a difference is the first term minus the summand
  // after it, a sum its summands, a literal among them a constant; a variable or another term is a polynomial of a
  // single factor
  def read(ring: Ring, expr: Expr): Poly =
    expr match
      case ring.minus(left, right) => minus(read(ring, left), summand(ring, right))
      case ring.plus(args)         => args.map(summand(ring, _)).foldLeft(zero)(plus)
      case _                       => summand(ring, expr)

  def summand(ring: Ring, expr: Expr): Poly =
    expr match
      case Lit(n, _) => const(rational(n))
      case _         => (Rational(0), List(Mono.read(ring, expr)))

  // the linear constraint left < right (strict) or left <= right over the monomials of the sides, which are in normal
  // form, as 0 < right - left or 0 <= right - left, the atoms of the simplex being the factors of the monomials; on
  // Int, whose coefficients in normal form are integers, 0 < p is 0 <= p - 1
  def constraint(ring: Ring, left: Expr, right: Expr, strict: Boolean): Constraint[List[Expr]] =
    val (const, monos) = minus(read(ring, right), read(ring, left))
    val form = Linear(const, monos.map((coeff, factors) => (factors, coeff)))
    if strict && ring.typ == Sort.int
    then Constraint(Linear(form.const - Rational(1), form.coeffs), false)
    else Constraint(form, strict)

  // the value of a literal of Int or Real
  def rational(value: Any): Rational =
    value match
      case n: BigInt   => Rational(n)
      case r: Rational => r

// the term of a monomial and, inversely, the monomial of a summand of a term in normal form (see read); unapply
// matches every term of Int or Real, a single factor being a monomial, so it is no view for rewriting (unlike
// Poly.unapply)
object Mono:
  // a coefficient of 1 is omitted and -1 becomes a negation, such that the term reads as it was written
  def apply(ring: Ring, mono: Mono): Expr =
    val (coeff, factors) = mono
    if factors.isEmpty then ring.lit(coeff)
    else if coeff == Rational(1) then ring.times(factors)
    else if coeff == Rational(-1) then ring.uminus(ring.times(factors))
    else ring.times(ring.lit(coeff) :: factors)

  // -(f₁ * ... * fₙ), c * f₁ * ... * fₙ for a literal c, f₁ * ... * fₙ, or a single factor
  def unapply(expr: Expr): Option[(Ring, Mono)] =
    Ring(expr.typ) match
      case Some(ring) =>
        Some((ring, read(ring, expr)))

      case None =>
        None

  def read(ring: Ring, expr: Expr): Mono =
    expr match
      case ring.uminus(arg) =>
        (Rational(-1), factors(ring, arg))

      case ring.times(Lit(c, _) :: factors) =>
        (Poly.rational(c), factors)

      case _ =>
        (Rational(1), factors(ring, expr))

  def factors(ring: Ring, expr: Expr): List[Expr] =
    expr match
      case ring.times(args) => args
      case _                => List(expr)
