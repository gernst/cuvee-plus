package cuvee.simplify

import cuvee.core._

// the context of a position in a formula: the facts that hold there, formulas in normal form (see Normalize), literals
// and the others, e.g. nested clauses among the antecedents and negated alternatives among the succedents; for now a
// list of facts, which decides formulas by lookup only
case class Context(facts: List[Expr]):
  // the context in which `phis` hold: their conjuncts are facts, except true
  def assume(phis: List[Expr]): Context =
    copy(facts = phis.flatMap(And.flattenStrong) ++ facts)

  def assume(phi: Expr): Context =
    assume(List(phi))

  // the context in which `phis` fail: the negations of their disjuncts are facts (see Normalize.not), except that of
  // false
  def deny(phis: List[Expr]): Context =
    copy(facts = phis.flatMap(Or.flattenStrong).map(Normalize.not) ++ facts)

  def deny(phi: Expr): Context =
    deny(List(phi))

  // whether `phi` holds in the context, also if the context is inconsistent
  def implied(phi: Expr): Boolean =
    phi == True || inconsistent || facts.contains(phi)

  // whether `phi` fails in the context, also if the context is inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || inconsistent || facts.contains(Normalize.not(phi))

  // whether the facts contradict each other: false among them, or a fact and its negation
  def inconsistent: Boolean =
    facts.contains(False) || facts.exists(phi => facts.contains(Normalize.not(phi)))

object Context:
  val empty =
    Context(Nil)
