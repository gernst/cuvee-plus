package cuvee.simplify.seqn

import util.Rational
import cuvee.core._
import cuvee.simplify.Comparison

// the case splits that the expensive phase tries on a sequent (see Simplify.split), each a list of cases, formulas one
// of which holds: the alternatives of a clause among the facts, the order of the index of a write and that of a read
// over it, on Int one less than the other or the other way round, since the simplex does not combine a disequation
// with bounds, the values of an integer term whose bounds in the theories leave few, and the values of a remainder by
// a small literal, in this order, at most `splits` (see Simplify.splits)
object Cases:
  def splits(theories: Theories, seqn: Seqn, splits: Int): List[List[Expr]] =
    val literals = seqn.literals
    val candidates = alternatives(seqn) ++ indices(literals) ++ values(theories, seqn, splits) ++ remainders(literals, splits)
    candidates.distinct.take(splits)

  // the alternatives of the clauses among the facts without variables: not (g₁ && ... && gₙ) holds if one gᵢ fails
  def alternatives(seqn: Seqn): List[List[Expr]] =
    for case Fact.Node(Seqn(Nil, gs), _) <- seqn.facts
    yield
      for g <- gs
      yield Not(g.assumption)

  def indices(literals: List[Expr]): List[List[Expr]] =
    val terms =
      for
        phi <- literals
        term <- cuvee.simplify.Simplify.subterms(phi)
      yield term
    val pairs =
      for case Select(Store(_, i, _), j) <- terms.distinct
      yield
        if i.typ == Sort.int
        then List(Eq(i, j), Ints.lt(i, j), Ints.lt(j, i))
        else List(Eq(i, j), Not(Eq(i, j)))
    pairs.distinct

  // the values of the integer terms of comparisons among the facts whose bounds in the theories of the facts leave at
  // most `splits`
  def values(theories: Theories, seqn: Seqn, splits: Int): List[List[Expr]] =
    for
      case Fact.Literal(Comparison(con), _) <- seqn.facts
      case List(term) <- con.form.coeffs.keys.toList
      if term.typ == Sort.int
      case (Some(lower), Some(upper)) <- List(theories.linear.bounds(Map(List(term) -> Rational(1))))
      if lower.d.isZero && upper.d.isZero && upper.c - lower.c < Rational(splits)
    yield
      for value <- (lower.c.num to upper.c.num).toList
      yield Eq(term, Lit(value, Sort.int))

  // the values of the remainders by a literal of at most `splits`
  def remainders(literals: List[Expr], splits: Int): List[List[Expr]] =
    val terms =
      for
        phi <- literals
        term <- cuvee.simplify.Simplify.subterms(phi)
      yield term
    for
      case term @ Ints.mod(_, Lit(n: BigInt, _)) <- terms.distinct
      if 2 <= n.abs && n.abs <= splits
    yield
      for value <- (BigInt(0) until n.abs).toList
      yield Eq(term, Lit(value, Sort.int))
