package cuvee.simplify

import cuvee.core._

// the context of a position in a formula: the facts that hold there, literals in normal form (see Normalize), i.e.
// atoms, negated atoms, and comparisons, which are never negated; for now a list of facts, which decides literals by
// lookup only
case class Context(facts: List[Expr]):
  def assume(phi: Expr): Context =
    copy(facts = phi :: facts)

  def assume(phis: List[Expr]): Context =
    phis.foldLeft(this)(_.assume(_))

  // whether `phi` holds in the context, also if the context is inconsistent
  def implied(phi: Expr): Boolean =
    phi == True || inconsistent || facts.contains(phi)

  // whether `phi` fails in the context, also if the context is inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || inconsistent || facts.contains(Normalize.not(phi))

  // whether the facts contradict each other: false among them, or a literal and its negation
  def inconsistent: Boolean =
    facts.contains(False) || facts.exists(phi => facts.contains(Normalize.not(phi)))

object Context:
  val empty =
    Context(Nil)
