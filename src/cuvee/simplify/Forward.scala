package cuvee.simplify

import cuvee.core._

// a forward rule: the instances of `fact` by the bindings of `vars` under which the terms of `triggers` match terms
// that occur, e.g. a[k] >= 0 of forall t. 0 <= t < i ==> a[t] >= 0 at a read a[k]; the terms of a multi-pattern match
// with one binding; the other free variables of the triggers are fixed, e.g. the array a above
case class Forward(vars: List[Var], triggers: List[Expr], fact: Expr)

object Forward:
  // the forward rules of a quantified fact, one per pattern, given by `patterns` (see Forward.patterns) or else
  // computed (see triggers), those whose terms bind all its variables
  def from(patterns: Map[Expr, List[List[Expr]]], phi: Expr): List[Forward] =
    phi match
      case All(ys, body) =>
        val candidates = patterns.getOrElse(phi, triggers(ys, body).map(List(_)))
        for
          terms <- candidates
          if ys.forall(y => terms.exists(_.free.contains(y)))
        yield Forward(ys, terms, body)

      case _ =>
        Nil

  // the patterns of the quantified axioms among the commands, by the axiom, each the list of its terms (see
  // Parser.assertion), e.g. those of the prelude of a Dafny query
  def patterns(cmds: List[Cmd]): Map[Expr, List[List[Expr]]] =
    val pairs =
      for
        case Assert(Axiom, Nil, phi, attrs) <- cmds
        patterns =
          for terms <- attrs.values[List[?]]("pattern")
          yield
            for case term: Expr <- terms
            yield term
        if patterns.nonEmpty
      yield phi -> patterns
    pairs.toMap

  // the triggers of a quantified formula: the least applications in its body that contain all its variables and are no
  // arithmetic, formula, or variable, e.g. a[t] of forall t. 0 <= t < i ==> a[t] >= 0
  def triggers(ys: List[Var], body: Expr): List[Expr] =
    val candidates =
      for
        case term @ App(_, _, _, args) <- Simplify.subterms(body)
        if args.nonEmpty && !term.isArith && term.typ != Sort.bool && ys.forall(term.free.contains)
      yield term
    val least =
      for
        term <- candidates
        if !candidates.exists(other => other != term && Simplify.subterms(term).contains(other))
      yield term
    least.distinct

  // the instances of a rule with their generation, one more than that of the terms matched, by the bindings under
  // which each trigger matches one of its candidates, given with their generation, modulo the classes (see
  // Rewrite.bind)
  def instances(classes: Classes, rule: Forward, candidates: List[List[(Expr, Int)]]): List[(Expr, Int)] =
    val Forward(vars, triggers, fact) = rule
    for (Binding(su, _), generation) <- matches(classes, triggers, candidates, fixed(triggers, vars), 0)
    yield (Subst.from(vars, vars.map(su))(fact), generation + 1)

  // the free variables of the triggers other than `vars` bound to themselves, so that they match only their class
  def fixed(triggers: List[Expr], vars: List[Var]): Binding =
    val others = triggers.flatMap(_.free).toSet -- vars
    val su =
      for x <- others
      yield x -> (x: Expr)
    Binding(su.toMap, false)

  // the bindings by which each trigger matches one of its candidates, extending `binding`, with the greatest
  // generation of the terms matched
  def matches(
      classes: Classes,
      triggers: List[Expr],
      candidates: List[List[(Expr, Int)]],
      binding: Binding,
      generation: Int
  ): List[(Binding, Int)] =
    (triggers, candidates) match
      case (Nil, Nil) =>
        List((binding, generation))

      case (trigger :: triggers_, terms :: candidates_) =>
        for
          (term, generation_) <- terms
          binding_ <- Rewrite.bind(classes, trigger, term, binding)
          result <- matches(classes, triggers_, candidates_, binding_, generation max generation_)
        yield result

      case _ =>
        Nil
