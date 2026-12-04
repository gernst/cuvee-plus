package cuvee.simplify

import util.Rational
import cuvee.core._
import cuvee.core.Expr.given

// a coefficient times the product of its factors, the subterms that are no arithmetic (see Poly), in the order in
// which they occur; not normalized: factors may repeat and the coefficient may be 0, normal forms are left to the
// simplifier
case class Mono(coeff: Rational, factors: List[Expr]):
  def unary_- : Mono =
    Mono(-coeff, factors)

  def *(that: Rational): Mono =
    Mono(coeff * that, factors)

  def *(that: Mono): Mono =
    Mono(coeff * that.coeff, factors ++ that.factors)

  // a coefficient of 1 is omitted and -1 becomes a negation, such that the term reads as it was written
  def toExpr(ring: Ring): Expr =
    if factors.isEmpty then ring.lit(coeff)
    else if coeff == Rational(1) then ring.times(factors)
    else if coeff == Rational(-1) then ring.uminus(ring.times(factors))
    else ring.times(ring.lit(coeff) :: factors)

// a polynomial with rational coefficients over the terms that are no arithmetic, of the sort `sort` (Int or Real),
// whose coefficients are integers on Int; sums and products are flattened and products multiplied out, but nothing is
// merged, sorted, or dropped (see Mono); its companion's apply and unapply are those of the terms (see object Poly), so
// a polynomial itself is built by new Poly(...) (see Poly.from)
case class Poly(sort: Type, const: Rational, monos: List[Mono]):
  def ring: Ring =
    Ring(sort).get

  def unary_- : Poly =
    Poly.from(sort, -const, monos.map(-_))

  def +(that: Poly): Poly =
    Poly.from(sort, const + that.const, monos ++ that.monos)

  def -(that: Poly): Poly =
    this + -that

  def *(that: Rational): Poly =
    Poly.from(sort, const * that, monos.map(_ * that))

  // multiplied out: (c + ms) * (d + ns) = c * d + ms * d + c * ns + ms * ns
  def *(that: Poly): Poly =
    val products =
      for m <- monos; n <- that.monos
      yield m * n
    Poly.from(sort, const * that.const, monos.map(_ * that.const) ++ that.monos.map(_ * const) ++ products)

  // the normal form: the factors of each monomial in the order of terms (see Expr.structural), monomials with the
  // same factors merged, those with coefficient 0 dropped, and the monomials in the order of their factors; its term
  // (see toExpr) is read back into the same polynomial by Poly.from
  def normalize: Poly =
    val merged =
      monos
        .map(mono => Mono(mono.coeff, mono.factors.sorted))
        .groupMapReduce(_.factors)(_.coeff)(_ + _)
        .collect { case (factors, coeff) if !coeff.isZero => Mono(coeff, factors) }
        .toList
        .sortBy(_.factors)(using Ordering.Implicits.seqOrdering[List, Expr])
    Poly.from(sort, const, merged)

  // the monomials and the constant with positive coefficients, e.g. 2 * y of 2 * y - x - 1
  def positive: Poly =
    Poly.from(sort, if const.isPositive then const else Rational(0), monos.filter(_.coeff.isPositive))

  // the monomials and the constant with negative coefficients, negated, e.g. x + 1 of 2 * y - x - 1
  def negative: Poly =
    (-this).positive

  // 0 < this in normal form: decided if the polynomial is constant, otherwise negative < positive, whose sides have
  // positive coefficients only, e.g. x + 1 < 2 * y for 2 * y - x - 1
  def lt: Expr =
    if monos.isEmpty
    then if const.isPositive then True else False
    else if sort == Sort.int
    then Ints.lt(negative.toExpr, positive.toExpr)
    else Reals.lt(negative.toExpr, positive.toExpr)

  // 0 <= this likewise
  def le: Expr =
    if monos.isEmpty
    then if const.isNegative then False else True
    else if sort == Sort.int
    then Ints.le(negative.toExpr, positive.toExpr)
    else Reals.le(negative.toExpr, positive.toExpr)

  // the monomials in their order, then the constant unless it is 0 and there are monomials
  def toExpr: Expr =
    val const_ =
      if const.isZero && monos.nonEmpty
      then Nil
      else List(ring.lit(const))
    ring.plus(monos.map(_.toExpr(ring)) ++ const_)

// the view of arithmetic terms as polynomials, case Poly(sort, const, monos) => ..., and the term of a polynomial,
// Poly(sort, const, monos); the view matches only at the operators of arithmetic (Expr.isArith), never at a variable,
// a literal, or another application, which would become a polynomial of a single factor, be built back into the
// same term, and match again without end
object Poly:
  def apply(sort: Type, const: Rational, monos: List[Mono]): Expr =
    from(sort, const, monos).toExpr

  def unapply(expr: Expr): Option[(Type, Rational, List[Mono])] =
    if expr.isArith
    then
      val poly = from(expr)
      Some((poly.sort, poly.const, poly.monos))
    else None

  def from(sort: Type, const: Rational, monos: List[Mono]): Poly =
    new Poly(sort, const, monos)

  def const(sort: Type, n: Rational): Poly =
    from(sort, n, Nil)

  def factor(sort: Type, expr: Expr): Poly =
    from(sort, Rational(0), List(Mono(Rational(1), List(expr))))

  // the polynomial of a term of sort Int or Real, by its sums, differences, negations, products, and literals; on Real,
  // a division by a nonzero literal is the multiplication by its inverse; the other subterms are factors as they are
  def from(expr: Expr): Poly =
    val ring = Ring(expr.typ).get
    val sort = ring.typ

    expr match
      case ring.num(n: BigInt)     => const(sort, Rational(n))
      case ring.num(n: Rational)   => const(sort, n)
      case ring.uminus(arg)        => -from(arg)
      case ring.plus(args)         => args.map(from).foldLeft(const(sort, Rational(0)))(_ + _)
      case ring.minus(left, right) => from(left) - from(right)
      case ring.times(args)        => args.map(from).foldLeft(const(sort, Rational(1)))(_ * _)

      case Reals.div(left, Lit(r: Rational, _)) if sort == Sort.real && !r.isZero =>
        from(left) * (Rational(1) / r)

      case _ =>
        factor(sort, expr)
