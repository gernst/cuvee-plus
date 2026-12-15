package cuvee.simplify

import util.Rational
import cuvee.core._

// the bindings of the parameters of a pattern, and whether the pattern matched another member of a class than the
// term itself, i.e. unfolded a definition that the context knows
case class Binding(su: Map[Var, Expr], unfolded: Boolean)

// matching of patterns against terms (ideas/simplify.md, "Plan: the cheap simplifier"), for rules, conditions that
// bind variables, and triggers: modulo the classes, a parameter binds a term or matches a term of the class of its
// binding, an application matches the members of the class of the term that apply its function, a variable that is
// no parameter and any other term match the terms of their class; and modulo arithmetic as in -prove, at the
// operators of arithmetic only (see Expr.isArith), never at a variable or another application: sums summand by
// summand modulo associativity and commutativity, where one summand that is a parameter takes the rest, products
// factor by factor modulo commutativity, comparisons as the differences of their sides; constants are cancelled only
// within the sign of the term, e.g. p + 1 matches 3 * k + 2 with p = 3 * k + 1, but k + 1 does not match j, which
// would match every term; there is no division, 2 * p does not match 6
object Matching:
  // the bindings by which the patterns match the terms, extending `binding`
  def bind(classes: Classes, params: Set[Var], pats: List[Expr], exprs: List[Expr], binding: Binding): List[Binding] =
    (pats, exprs) match
      case (Nil, Nil) =>
        List(binding)

      case (pat :: pats, expr :: exprs) =>
        for
          binding_ <- bind(classes, params, pat, expr, binding)
          binding__ <- bind(classes, params, pats, exprs, binding_)
        yield binding__

      case _ =>
        Nil

  def bind(classes: Classes, params: Set[Var], pat: Expr, expr: Expr, binding: Binding): List[Binding] =
    val Binding(su, unfolded) = binding
    pat match
      case x: Var if params.contains(x) =>
        su.get(x) match
          case None                                      => List(Binding(su + (x -> expr), unfolded))
          case Some(bound) if classes.equal(bound, expr) => List(binding)
          case Some(_)                                   => Nil

      case _ if pat.isArith =>
        val Some(ring) = Ring(pat.typ): @unchecked
        val pattern = Poly.normalize(Poly.from(ring, pat))
        val results =
          for
            member <- classes.classOf(expr)
            if member.typ == pat.typ
            binding_ <- polys(classes, params, ring, pattern, Poly.normalize(Poly.from(ring, member)), false, Binding(su, unfolded || member != expr))
          yield binding_
        results.distinct

      case _ if comparison(pat).nonEmpty =>
        for
          (ring, strict, pattern) <- comparison(pat)
          (ring_, strict_, poly) <- comparison(expr)
          if ring == ring_ && strict == strict_
          binding_ <- polys(classes, params, ring, pattern, poly, true, binding)
        yield binding_

      case App(fun, _, _, pats) if pats.nonEmpty =>
        val results =
          for
            case member @ App(`fun`, _, _, args) <- classes.classOf(expr)
            if args.length == pats.length
            binding_ <- bind(classes, params, pats, args, Binding(su, unfolded || member != expr))
          yield binding_
        results.distinct

      case _ if classes.equal(pat, expr) =>
        List(binding)

      case _ =>
        Nil

  // a comparison as 0 < poly or 0 <= poly over the difference of its sides, the greater side minus the lesser one, on
  // Int 0 < p as 0 <= p - 1, also > and >= of patterns as written
  def comparison(expr: Expr): List[(Ring, Boolean, Poly)] =
    def diff(ring: Ring, left: Expr, right: Expr, strict: Boolean): List[(Ring, Boolean, Poly)] =
      val poly = Poly.normalize(Poly.minus(Poly.from(ring, right), Poly.from(ring, left)))
      if strict && ring.typ == Sort.int
      then List((ring, false, (poly._1 - Rational(1), poly._2)))
      else List((ring, strict, poly))

    expr match
      case Ints.lt(left, right)  => diff(Ints.ring, left, right, true)
      case Ints.le(left, right)  => diff(Ints.ring, left, right, false)
      case Ints.gt(left, right)  => diff(Ints.ring, right, left, true)
      case Ints.ge(left, right)  => diff(Ints.ring, right, left, false)
      case Reals.lt(left, right) => diff(Reals.ring, left, right, true)
      case Reals.le(left, right) => diff(Reals.ring, left, right, false)
      case Reals.gt(left, right) => diff(Reals.ring, right, left, true)
      case Reals.ge(left, right) => diff(Reals.ring, right, left, false)
      case _                     => Nil

  // a pattern polynomial against a polynomial: each monomial of the pattern against a monomial of the term with the
  // same coefficient, factor by factor; the last monomial of the pattern that is a parameter with coefficient 1 takes
  // the rest of the term, which must not be empty; the constants cancel if they are equal, or if the pattern's lies
  // between 0 and the term's, or for comparisons (`free`), whose constants move between the sides
  def polys(classes: Classes, params: Set[Var], ring: Ring, pattern: Poly, poly: Poly, free: Boolean, binding: Binding): List[Binding] =
    val (c, pats) = pattern
    val (d, monos) = poly
    val rest =
      pats.lastIndexWhere:
        case (k, List(x: Var)) => k == Rational(1) && params.contains(x) && !binding.su.contains(x)
        case _                 => false

    rest match
      case -1 =>
        if c != d
        then Nil
        else monomials(classes, params, pats, monos, binding).filter(_._2.isEmpty).map(_._1)

      case i =>
        val (_, List(x: Var)) = pats(i): @unchecked
        val others = pats.patch(i, Nil, 1)
        val cancels = free || c == d || c.isZero || (c.isPositive && c <= d) || (c.isNegative && d <= c)
        if !cancels
        then Nil
        else
          for
            (binding_, left) <- monomials(classes, params, others, monos, binding)
            remainder = (d - c, left)
            if left.nonEmpty || !remainder._1.isZero
            binding__ <- bind(classes, params, x, Poly(ring, Poly.normalize(remainder)), binding_)
          yield binding__

  // the monomials of the pattern each matched against a distinct monomial of the term, with the monomials of the term
  // that are left
  def monomials(classes: Classes, params: Set[Var], pats: List[Mono], monos: List[Mono], binding: Binding): List[(Binding, List[Mono])] =
    pats match
      case Nil =>
        List((binding, monos))

      case (k, factors) :: rest =>
        for
          (mono @ (l, factors_), index) <- monos.zipWithIndex
          if k == l && factors.length == factors_.length
          binding_ <- this.factors(classes, params, factors, factors_, binding)
          result <- monomials(classes, params, rest, monos.patch(index, Nil, 1), binding_)
        yield result

  // the factors of a monomial modulo commutativity, each pattern factor against a distinct factor of the term
  def factors(classes: Classes, params: Set[Var], pats: List[Expr], exprs: List[Expr], binding: Binding): List[Binding] =
    pats match
      case Nil =>
        if exprs.isEmpty then List(binding) else Nil

      case pat :: rest =>
        val results =
          for
            (expr, index) <- exprs.zipWithIndex
            binding_ <- bind(classes, params, pat, expr, binding)
            binding__ <- factors(classes, params, rest, exprs.patch(index, Nil, 1), binding_)
          yield binding__
        results.distinct
