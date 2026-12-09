package cuvee.simplify.seqn

import util.Constraint
import cuvee.Debug
import cuvee.core._
import cuvee.simplify.Binding
import cuvee.simplify.Classes
import cuvee.simplify.Comparison
import cuvee.simplify.Forward
import cuvee.simplify.Poly

// a forward rule of a clause, a nested sequent among the facts: the instances of the clause by the bindings of its
// variables under which its triggers match terms that the context knows (see Forwarding)
case class Rule(clause: Seqn, triggers: List[Expr]):
  // the clause with its variables replaced by their bindings, a sequent without variables
  def instance(su: Map[Var, Expr]): Seqn =
    val substitution = Subst.from(clause.xs, clause.xs.map(su))
    val facts =
      for fact <- clause.facts
      yield fact.subst(substitution)
    Seqn(Nil, facts)(None)

// forwarding as a theory of the context (ideas/simplify.md, "Instantiation, after resolution"): `patterns` give the
// triggers of the clauses of the prelude; instances are made up to the generation `bound`; `support` says whether the
// terms of new facts are registered, which is off for the prelude, so that it does not instantiate itself (set of
// support); `rules` are indexed by the function of each of their triggers, `terms` are the known terms by function,
// with their generation; `made` are the instances made, `fresh` those that the simplifier has not seen yet (see
// Simplifier.settle), and `pending` those that it could not decide yet (see Pending)
case class Forwarding(
    patterns: Map[Seqn, List[List[Expr]]],
    bound: Int,
    support: Boolean,
    rules: Map[Fun, List[Rule]],
    terms: Map[Fun, Map[Expr, Int]],
    made: Set[Seqn],
    fresh: List[(Seqn, Int)],
    pending: List[Pending]
):
  def rulesOf(fun: Fun): List[Rule] =
    rules.getOrElse(fun, Nil)

  def termsOf(fun: Fun): Map[Expr, Int] =
    terms.getOrElse(fun, Map())

  // the candidates of each trigger: the known terms that apply its function
  def candidates(triggers: List[Expr]): List[List[(Expr, Int)]] =
    for trigger <- triggers
    yield trigger match
      case App(fun, _, _, _) => termsOf(fun).toList
      case _                 => Nil

  // the forwarding after facts of a generation were added: their terms and the rules of their clauses (see add)
  def assume(classes: Classes, facts: List[Fact], generation: Int): Forwarding =
    val rules_ =
      for
        case Fact.Node(clause, _) <- facts
        rule <- Forwarding.rules(patterns, clause)
      yield rule
    add(classes, Forwarding.terms(facts), rules_, generation)

  // the forwarding that knows the terms of facts and of further literals, without the facts, e.g. those of a sequent
  // simplified in the context
  def know(classes: Classes, facts: List[Fact], literals: List[Expr]): Forwarding =
    val terms_ = (Forwarding.terms(facts) ++ Forwarding.terms(literals.map(Fact.Literal(_, false)))).distinct
    add(classes, terms_, Nil, 0)

  // the forwarding that knows the terms of facts of a generation, without the facts, e.g. those of a pending instance
  def known(classes: Classes, facts: List[Fact], generation: Int): Forwarding =
    val literals =
      for
        fact <- facts
        phi <- fact match
          case Fact.Literal(phi, _) => List(phi)
          case Fact.Node(seqn, _)   => seqn.literals
      yield Fact.Literal(phi, false)
    add(classes, Forwarding.terms(literals), Nil, generation)

  // the forwarding with terms and rules of a generation: the new terms, if they are supported, and the rules are
  // registered, the new terms matched against all rules and the new rules against all known terms (semi-naive), the
  // instances not made before are fresh; terms of the bound trigger no instances
  def add(classes: Classes, terms: List[App], rules_ : List[Rule], generation: Int): Forwarding =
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
          found <- Forwarding.instances(classes, rule, registered.candidates(rule.triggers))
        yield found
      registered.made(byTerms ++ byRules, "new terms and rules")

  // the forwarding after merges of classes: the known terms that contain a member of a merged class are matched
  // again, since a trigger may now match them modulo the classes, e.g. sum($LS(ly), LitInt(n)) the term
  // sum($LS($LZ), m) once m == 2 and LitInt(2) == 2
  def merged(classes: Classes, members: Set[Expr]): Forwarding =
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
      found <- Forwarding.instances(classes, rule, candidates)
    yield found

  // the instances found that were not made before and are within the bound, made and fresh; `source` for -debug stats
  def made(found: List[(Seqn, Int)], source: String): Forwarding =
    val new_ =
      for
        (instance, generation) <- found.distinct
        if generation <= bound && !made.contains(instance)
      yield (instance, generation)
    Debug.count("seqn instance made by " + source, new_.length)
    if new_.isEmpty
    then this
    else copy(made = made ++ new_.map(_._1), fresh = fresh ++ new_)

  // an instance that is not decided yet waits
  def wait(instance: Seqn, generation: Int): Forwarding =
    val watches =
      for phi <- instance.literals
      yield (phi, Watch.of(phi))
    copy(pending = Pending(instance, generation, watches) :: pending)

  // the pending instances fresh again of which the context decides a literal now that watches one of the signals of
  // new facts (see Context.decides), since only those may be decided by simplifying them again; the others keep
  // waiting, and only the literals that a signal concerns are looked up, as with watched literals
  def retry(signals: Set[Watch], decides: Expr => Boolean): Forwarding =
    val (woken, waiting) =
      pending.partition: p =>
        p.watches.exists((phi, watches) => watches.exists(signals.contains) && decides(phi))
    Debug.count("seqn instance retried", woken.length)
    if woken.isEmpty
    then this
    else copy(fresh = fresh ++ woken.map(p => (p.instance, p.generation)), pending = waiting)

  // the terms registered in a generation
  def register(terms_ : List[App], generation: Int): Forwarding =
    val terms__ =
      terms_.foldLeft(terms): (terms, term) =>
        val known = terms.getOrElse(term.fun, Map())
        terms + (term.fun -> (known + (term -> generation)))
    copy(terms = terms__)

  // the rules registered under the function of each of their triggers
  def register(rules_ : List[Rule]): Forwarding =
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

// an instance that its context does not decide yet, its generation, and its literals with what each watches, by
// which new facts that may decide it are recognized (see Forwarding.retry)
case class Pending(instance: Seqn, generation: Int, watches: List[(Expr, Set[Watch])])

// what a pending instance watches, by the theory that can decide its literals: the monomials of a comparison or of an
// equation of arithmetic, which a new constraint on them may decide, the terms of a literal, whose classes a merge may
// change, and an atom, which a new fact with it or its negation decides; new facts signal the same (see Watch.signals)
// and merges signal the terms of the merged classes, so that a fact on a variable that a pending instance mentions
// only in an equation of arrays does not wake it, while one that bounds the index of its comparison does
enum Watch:
  case Monomial(factors: List[Expr])
  case Term(term: Expr)
  case Atom(atom: Expr)

  // watches are compared often, their terms are large
  override lazy val hashCode: Int =
    scala.runtime.ScalaRunTime._hashCode(this)

object Watch:
  // the watches of a literal: its proper subterms, and what its theory decides it by
  def of(phi: Expr): Set[Watch] =
    val terms =
      for
        term <- cuvee.simplify.Simplify.subterms(phi)
        if term != phi
      yield Watch.Term(term)
    terms.toSet ++ decided(phi)

  // the signals of new facts
  def signals(facts: List[Fact]): Set[Watch] =
    val signals =
      for
        case Fact.Literal(phi, _) <- facts
        signal <- decided(phi)
      yield signal
    signals.toSet

  // by what a literal is decided: a comparison or an equation of arithmetic by its monomials, the test of a
  // conditional by its own, any other literal by its atom
  def decided(phi: Expr): Set[Watch] =
    phi match
      case Comparison(con) =>
        monomials(con)

      case Eq(left, right) if Ring(left.typ).isDefined =>
        monomials(Poly.constraint(Ring(left.typ).get, left, right, false)) + Watch.Atom(phi)

      case Not(Eq(left, right)) if Ring(left.typ).isDefined =>
        monomials(Poly.constraint(Ring(left.typ).get, left, right, false)) + Watch.Atom(Eq(left, right))

      case Ite(test, _, _) =>
        decided(test)

      case Not(atom) =>
        Set(Watch.Atom(atom))

      case _ =>
        Set(Watch.Atom(phi))

  def monomials(con: Constraint[List[Expr]]): Set[Watch] =
    val monomials =
      for factors <- con.form.coeffs.keys
      yield Watch.Monomial(factors)
    monomials.toSet

object Forwarding:
  val empty =
    Forwarding(Map(), 0, false, Map(), Map(), Set(), Nil, Nil)

  // the applications that facts mention outside nested sequents, at which triggers match
  def terms(facts: List[Fact]): List[App] =
    val terms =
      for
        case Fact.Literal(phi, _) <- facts
        case term @ App(_, _, _, args) <- cuvee.simplify.Simplify.subterms(phi)
        if args.nonEmpty
      yield term
    terms.distinct

  // the forward rules of a clause, one per pattern: given by `patterns`, else the least applications that bind all its
  // variables and are no arithmetic or formula (see Forward.triggers), else predicates that do, literals as triggers
  // (resolution); those whose terms bind all variables
  def rules(patterns: Map[Seqn, List[List[Expr]]], clause: Seqn): List[Rule] =
    val formula = clause.formula
    val candidates =
      patterns.get(clause) match
        case Some(listed) =>
          listed

        case None =>
          Forward.triggers(clause.xs, formula) match
            case Nil =>
              for predicate <- predicates(clause)
              yield List(predicate)

            case triggers =>
              for trigger <- triggers
              yield List(trigger)
    for
      terms <- candidates
      if clause.xs.nonEmpty && clause.xs.forall(x => terms.exists(_.free.contains(x)))
    yield Rule(clause, terms)

  // the atoms among the literal facts of a clause that apply a function other than equality and bind all its
  // variables, e.g. $Is(c, T)
  def predicates(clause: Seqn): List[Expr] =
    val atoms =
      for
        case Fact.Literal(phi, _) <- clause.facts
        case atom @ App(fun, _, _, args) <- List(Forwarding.atom(phi))
        if args.nonEmpty && !atom.isArith && fun != Fun.eq_ && clause.xs.forall(atom.free.contains)
      yield atom
    atoms.distinct

  // the atom of a literal
  def atom(phi: Expr): Expr =
    phi match
      case Not(atom) => atom
      case _         => phi

  // the instances of a rule with their generation, one more than that of the terms matched (see Forward.matches)
  def instances(classes: Classes, rule: Rule, candidates: List[List[(Expr, Int)]]): List[(Seqn, Int)] =
    val binding = Forward.fixed(rule.triggers, rule.clause.xs)
    for (Binding(su, _), generation) <- Forward.matches(classes, rule.triggers, candidates, binding, 0)
    yield (rule.instance(su), generation + 1)
