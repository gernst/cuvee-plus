package cuvee.simplify

import cuvee.core._

// what a context needs to stay closed under the instances of its quantified facts (see Context.instantiate):
// `patterns` give the triggers of quantified facts (see Forward.from), instances are made up to the generation
// `bound`, 0 for none; `rules` are the forward rules of the quantified facts, indexed by the function at the top of
// each of their triggers, `terms` the terms that the facts mention outside quantifiers, by the function at their top,
// with their generation, the least one in which they occur, `made` the instances made so far, and `pending` those
// with their generation whose premises did not hold yet (see Context.derive)
case class Instances(
    patterns: Map[Expr, List[List[Expr]]],
    bound: Int,
    rules: Map[Fun, List[Forward]],
    terms: Map[Fun, Map[Expr, Int]],
    made: Set[Expr],
    pending: List[(Expr, Int)]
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
  // no instances
  val empty =
    Instances(Map(), 0, Map(), Map(), Set(), Nil)

  // instances up to the generation `bound`, triggered by `patterns` where they are given
  def apply(patterns: Map[Expr, List[List[Expr]]], bound: Int): Instances =
    Instances(patterns, bound, Map(), Map(), Set(), Nil)
