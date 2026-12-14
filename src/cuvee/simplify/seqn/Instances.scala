package cuvee.simplify.seqn

import cuvee.Debug
import cuvee.core._
import cuvee.simplify.Classes

// a forward rule of a node, a quantified clause: the instances of the clause by the bindings of its variables under
// which its triggers match terms that are known (see Instances); `source` is the node of a sequent that the rule
// comes from, none for the prelude
case class Forward(clause: Seqn, triggers: List[Expr], source: Option[Seqn]):
  // the clause with its variables replaced by their bindings, a sequent without variables
  def instance(su: Map[Var, Expr]): Seqn =
    val substitution = Subst.from(clause.xs, clause.xs.map(su))
    val facts =
      for fact <- clause.facts
      yield fact.subst(substitution)
    Seqn(Nil, facts)

// the theory of instances (ideas/simplify.md, "Instantiation, after resolution"): `patterns` give the triggers of the
// clauses of the prelude; instances are made up to the generation `bound`; `support` says whether the terms of new
// facts are known, which is off for the prelude, so that it does not instantiate itself (set of support); `rules` are
// indexed by the function of each of their triggers, `terms` are the known terms by function, with their generation;
// `made` are the instances made, `fresh` those that the frame has not processed yet, and `pending` those that it could
// not decide yet (see Pending)
case class Instances(
    patterns: Map[Seqn, List[List[Expr]]],
    bound: Int,
    support: Boolean,
    rules: Map[Fun, List[Forward]],
    terms: Map[Fun, Map[Expr, Int]],
    made: Set[Seqn],
    fresh: List[(Seqn, Int)],
    pending: List[Pending]
):
  def rulesOf(fun: Fun): List[Forward] =
    rules.getOrElse(fun, Nil)

  def termsOf(fun: Fun): Map[Expr, Int] =
    terms.getOrElse(fun, Map())

  // the candidates of each trigger: the known terms that apply its function
  def candidates(triggers: List[Expr]): List[List[(Expr, Int)]] =
    for trigger <- triggers
    yield trigger match
      case App(fun, _, _, _) => termsOf(fun).toList
      case _                 => Nil

  // the instances after units and nodes of a generation were added: their terms, and the rules of the nodes, whose
  // source they are if `sourced` (see add)
  def assume(classes: Classes, units: List[Expr], nodes: List[Seqn], generation: Int, sourced: Boolean): Instances =
    val rules_ =
      for
        node <- nodes
        rule <- Instances.rules(patterns, node, if sourced then Some(node) else None)
      yield rule
    add(classes, Instances.terms(units), rules_, generation)

  // the instances that know the terms of literals of a generation, without assuming them, e.g. those of a sequent
  // simplified in the context, or of a pending instance
  def know(classes: Classes, literals: List[Expr], generation: Int, scope: Set[Var]): Instances =
    val terms =
      for
        term <- Instances.terms(literals)
        if term.free.subsetOf(scope)
      yield term
    add(classes, terms, Nil, generation)

  // the instances with terms and rules of a generation: the new terms, if they are supported, and the rules are
  // registered, the new terms matched against all rules and the new rules against all known terms (semi-naive), the
  // instances not made before are fresh; terms of the bound trigger no instances
  def add(classes: Classes, terms: List[App], rules_ : List[Forward], generation: Int): Instances =
    val terms_ =
      if support
      then
        for
          term <- terms
          if !termsOf(term.fun).contains(term)
        yield term
      else Nil
    if generation >= bound || terms_.isEmpty && rules_.isEmpty
    then this
    else
      val registered = register(terms_, generation).register(rules_)
      val byTerms = registered.matches(classes, terms_.map((_, generation)))
      val byRules =
        for
          rule <- rules_
          found <- Instances.instances(classes, rule, registered.candidates(rule.triggers))
        yield found
      registered.made(byTerms ++ byRules, "new terms and rules")

  // the instances after merges of classes: the known terms that contain a member of a merged class are matched
  // again, since a trigger may now match them modulo the classes, e.g. sum($LS(ly), LitInt(n)) the term
  // sum($LS($LZ), m) once m == 2 and LitInt(2) == 2
  def merged(classes: Classes, members: Set[Expr]): Instances =
    if members.isEmpty
    then this
    else
      val affected =
        for
          (_, known) <- terms.toList
          case (term @ App(_, _, _, _), generation) <- known.toList
          if generation < bound && cuvee.simplify.Simplify.subterms(term).exists(members.contains)
        yield (term, generation)
      made(matches(classes, affected), "merges")

  // the instances of the rules at terms with their generations, each term at the triggers of its function, the
  // other triggers at all known terms
  def matches(classes: Classes, terms_ : List[(App, Int)]): List[(Seqn, Int)] =
    for
      (term, generation) <- terms_
      rule <- rulesOf(term.fun)
      case (App(fun, _, _, _), position) <- rule.triggers.zipWithIndex
      if fun == term.fun
      candidates = this.candidates(rule.triggers).updated(position, List((term, generation)))
      found <- Instances.instances(classes, rule, candidates)
    yield found

  // the instances found that were not made before and are within the bound, made and fresh; `source` for -debug stats
  def made(found: List[(Seqn, Int)], source: String): Instances =
    val new_ =
      for
        (instance, generation) <- found.distinct
        if generation <= bound && !made.contains(instance)
      yield (instance, generation)
    Debug.count("seqn instance made by " + source, new_.length)
    if new_.isEmpty
    then this
    else copy(made = made ++ new_.map(_._1), fresh = fresh ++ new_)

  // the instances without the fresh ones, which the frame takes to process them
  def taken: Instances =
    copy(fresh = Nil)

  // an instance that is not decided yet waits
  def wait(instance: Seqn, generation: Int): Instances =
    copy(pending = Pending(instance, generation) :: pending)

  // the pending instances fresh again of which the theories now decide a literal, since only those change when they
  // are simplified again; the others keep waiting
  def retry(decides: Expr => Boolean): Instances =
    val (woken, waiting) =
      pending.partition(_.instance.literals.exists(decides))
    Debug.count("seqn instance retried", woken.length)
    if woken.isEmpty
    then this
    else copy(fresh = fresh ++ woken.map(p => (p.instance, p.generation)), pending = waiting)

  // the instances without the forward rules of a node, for the frame of that node
  def without(node: Seqn): Instances =
    val rules_ =
      for (fun, list) <- rules
      yield fun -> list.filter(_.source != Some(node))
    copy(rules = rules_)

  // the terms registered in a generation
  def register(terms_ : List[App], generation: Int): Instances =
    val terms__ =
      terms_.foldLeft(terms): (terms, term) =>
        val known = terms.getOrElse(term.fun, Map())
        terms + (term.fun -> (known + (term -> generation)))
    copy(terms = terms__)

  // the rules registered under the function of each of their triggers
  def register(rules_ : List[Forward]): Instances =
    val pairs =
      for
        rule <- rules_
        case App(fun, _, _, _) <- rule.triggers.distinct
      yield fun -> rule
    val indexed =
      pairs.foldLeft(rules): (rules, pair) =>
        val (fun, rule) = pair
        rules + (fun -> (rules.getOrElse(fun, Nil) :+ rule))
    copy(rules = indexed)

// an instance that the theories do not decide yet, and its generation
case class Pending(instance: Seqn, generation: Int)

object Instances:
  val empty =
    Instances(Map(), 0, false, Map(), Map(), Set(), Nil, Nil)

  // the applications that literals mention, at which triggers match
  def terms(literals: List[Expr]): List[App] =
    val terms =
      for
        phi <- literals
        case term @ App(_, _, _, args) <- cuvee.simplify.Simplify.subterms(phi)
        if args.nonEmpty
      yield term
    terms.distinct

  // the forward rules of a node, one per pattern: given by `patterns`, else the least applications that bind all its
  // variables and are no arithmetic or formula (see cuvee.simplify.Forward.triggers), else predicates that do, literals
  // as triggers (resolution); those whose terms bind all variables; the triggers are found in the body without the
  // binder of the node, below which subterms does not look
  def rules(patterns: Map[Seqn, List[List[Expr]]], node: Seqn, source: Option[Seqn]): List[Forward] =
    val formula = Seqn(Nil, node.facts).formula
    val candidates =
      patterns.get(node) match
        case Some(listed) =>
          listed

        case None =>
          cuvee.simplify.Forward.triggers(node.xs, formula) match
            case Nil =>
              for predicate <- predicates(node)
              yield List(predicate)

            case triggers =>
              for trigger <- triggers
              yield List(trigger)
    for
      terms <- candidates
      if node.xs.nonEmpty && node.xs.forall(x => terms.exists(_.free.contains(x)))
    yield Forward(node, terms, source)

  // the atoms among the literal facts of a node that apply a function other than equality and bind all its variables,
  // e.g. $Is(c, T)
  def predicates(node: Seqn): List[Expr] =
    val atoms =
      for
        case Fact.Literal(phi, _) <- node.facts
        case atom @ App(fun, _, _, args) <- List(Instances.atom(phi))
        if args.nonEmpty && !atom.isArith && fun != Fun.eq_ && node.xs.forall(atom.free.contains)
      yield atom
    atoms.distinct

  // the atom of a literal
  def atom(phi: Expr): Expr =
    phi match
      case Not(atom) => atom
      case _         => phi

  // the instances of a rule with their generation, one more than that of the terms matched (see
  // cuvee.simplify.Forward.matches)
  def instances(classes: Classes, rule: Forward, candidates: List[List[(Expr, Int)]]): List[(Seqn, Int)] =
    val binding = cuvee.simplify.Forward.fixed(rule.triggers, rule.clause.xs)
    for (cuvee.simplify.Binding(su, _), generation) <- cuvee.simplify.Forward.matches(classes, rule.triggers, candidates, binding, 0)
    yield (rule.instance(su), generation + 1)
