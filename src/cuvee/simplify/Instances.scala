package cuvee.simplify

import cuvee.core._

// what a context needs for the instances of its quantified equations and comparisons (see Context.instantiate,
// Context.at): `rules` are the forward rules, indexed by the function at the top of each of their triggers, `terms` the
// terms of the goal outside quantifiers, by the function at their top, with their generation, 0, and `made` the
// instances made so far; instances are of one generation, made at terms of the goal only (ideas/simplify.md, "Plan:
// the cheap simplifier")
case class Instances(
    rules: Map[Fun, List[Forward]],
    terms: Map[Fun, Map[Expr, Int]],
    made: Set[Expr]
):
  // the forward rules with a trigger that applies `fun`
  def rulesOf(fun: Fun): List[Forward] =
    rules.getOrElse(fun, Nil)

  // the known terms that apply `fun`, with their generation
  def termsOf(fun: Fun): Map[Expr, Int] =
    terms.getOrElse(fun, Map())

  def known(term: App): Boolean =
    termsOf(term.fun).contains(term)

  // the candidates of each trigger: the known terms that apply its function
  def candidates(triggers: List[Expr]): List[List[(Expr, Int)]] =
    for trigger <- triggers
    yield trigger match
      case App(fun, _, _, _) => termsOf(fun).toList
      case _                 => Nil

  // the terms registered in a generation, those known already keep theirs, which is not larger
  def register(terms_ : List[App], generation: Int): Instances =
    val terms__ =
      terms_.foldLeft(terms): (terms, term) =>
        val known = terms.getOrElse(term.fun, Map())
        if known.contains(term)
        then terms
        else terms + (term.fun -> (known + (term -> generation)))
    copy(terms = terms__)

  // the rules registered under the function of each of their triggers
  def register(rules_ : List[Forward]): Instances =
    val rules__ =
      for
        rule <- rules_
        case App(fun, _, _, _) <- rule.triggers.distinct
      yield fun -> rule
    val indexed =
      rules__.foldLeft(rules): (rules, pair) =>
        val (fun, rule) = pair
        rules + (fun -> (rules.getOrElse(fun, Nil) :+ rule))
    copy(rules = indexed)

object Instances:
  val empty =
    Instances(Map(), Map(), Set())
