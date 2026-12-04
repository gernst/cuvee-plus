package cuvee.simplify

import util.Rational
import cuvee.core._
import cuvee.core.Expr.given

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
    val order = Ordering.Implicits.seqOrdering[List, Expr]
    (const, nonzero.sortBy(_._2)(using order))

  // the monomials and the constant with negative coefficients, negated, and those with positive ones, the sides of a
  // comparison with positive summands only, e.g. x + 1 and 2 * y of 2 * y - x - 1
  def partition(poly: Poly): (Poly, Poly) =
    val (const, monos) = poly
    val (negative, positive) = monos.partition(_._1.isNegative)
    val left = (if const.isNegative then -const else Rational(0), negative.map((coeff, factors) => (-coeff, factors)))
    val right = (if const.isNegative then Rational(0) else const, positive)
    (left, right)

  // 0 < poly in normal form: decided if the polynomial is constant, otherwise the sides of partition, e.g. x + 1 < 2 * y
  // for 2 * y - x - 1; on Int, for readability, a < b + c is a <= b + c - 1 for a constant c > 0, which then is on
  // the side where le does not reduce it again
  def lt(ring: Ring, poly: Poly): Expr =
    poly match
      case (const, Nil) =>
        if const.isPositive then True else False

      case _ =>
        partition(poly) match
          case (left, (const, monos)) if ring.typ == Sort.int && const.isPositive =>
            Ints.le(Poly(ring, left), Poly(ring, (const - Rational(1), monos)))

          case (left, right) if ring.typ == Sort.int =>
            Ints.lt(Poly(ring, left), Poly(ring, right))

          case (left, right) =>
            Reals.lt(Poly(ring, left), Poly(ring, right))

  // 0 <= poly likewise; on Int, a + c <= b is a + c - 1 < b for a constant c > 0
  def le(ring: Ring, poly: Poly): Expr =
    poly match
      case (const, Nil) =>
        if const.isNegative then False else True

      case _ =>
        partition(poly) match
          case ((const, monos), right) if ring.typ == Sort.int && const.isPositive =>
            Ints.lt(Poly(ring, (const - Rational(1), monos)), Poly(ring, right))

          case (left, right) if ring.typ == Sort.int =>
            Ints.le(Poly(ring, left), Poly(ring, right))

          case (left, right) =>
            Reals.le(Poly(ring, left), Poly(ring, right))

  // 0 = poly: decided if the polynomial is constant, otherwise the sides of partition, e.g. x + 1 = 2 * y for
  // 2 * y - x - 1; the orientation of the equation is not decided here
  def eq(ring: Ring, poly: Poly): Expr =
    poly match
      case (const, Nil) =>
        if const.isZero then True else False

      case _ =>
        val (left, right) = partition(poly)
        Eq(Poly(ring, left), Poly(ring, right))

  // the term of a polynomial: the monomials in their order, then the constant unless it is 0 and there are monomials
  def apply(ring: Ring, poly: Poly): Expr =
    val (const, monos) = poly
    val const_ =
      if const.isZero && monos.nonEmpty
      then Nil
      else List(ring.lit(const))
    ring.plus(monos.map(Mono(ring, _)) ++ const_)

  // the polynomial of a term in normal form, i.e. the term of a normalized polynomial (see normalize, apply), read off
  // without normalizing: a sum is its summands, a literal among them, the last one, its constant; a variable or another
  // term is a polynomial of a single factor
  def read(ring: Ring, expr: Expr): Poly =
    val summands =
      expr match
        case ring.plus(args) => args
        case _               => List(expr)

    summands.foldLeft(zero):
      case ((const, monos), Lit(n, _)) => (const + rational(n), monos)
      case ((const, monos), summand)   => (const, monos :+ Mono.read(ring, summand))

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
