package cuvee.simplify.seqn

import cuvee.core._
import cuvee.simplify.Classes

// a rewrite rule lhs → rhs if all of conds hold: `params` are its variables, bound by matching the left-hand side, an
// application; other variables of the rule are those of the enclosing sequents, which match only terms of their class;
// `ordered` are pairs of parameters whose bindings must be in the order of terms (ordered rewriting); `source` is the
// node of a sequent that the rule comes from, none for the rules of the prelude and the theories, so that a node is
// not rewritten by its own rule (ideas/simplify.md, "Rules")
case class Rule(
    name: String,
    params: List[Var],
    lhs: App,
    rhs: Expr,
    conds: List[Expr],
    ordered: List[(Var, Var)],
    source: Option[Seqn]
)

// the bindings of the parameters of a pattern, and whether the pattern matched another member of a class than the term
// itself, i.e. unfolded a definition that the context knows
case class Binding(su: Map[Var, Expr], unfolded: Boolean)

object Rule:
  // a rule of the parent package (see cuvee.simplify.Rules), whose variables are those of its left-hand side
  def from(rule: cuvee.simplify.Rule): Rule =
    val cuvee.simplify.Rule(name, lhs, rhs, conds, ordered) = rule
    Rule(name, lhs.free.toList, lhs, rhs, conds, ordered, None)

  // the rewrite rule of a node, if its conclusion is one: the conclusion is the negation of the fact marked `concl`,
  // else of the last literal, the other facts, literals, are the conditions; an equation of an axiom whose left side as
  // written is an application that binds all variables of the node and differs from the right side is a rule from left
  // to right, an atom other than arithmetic is a rule to true or false; the equations of other nodes give no rule, as
  // they state relations whose instances go into the classes (∀i. a[i] = b[i] from a[t] and from b[t]), and neither do
  // comparisons and nodes with nested facts, whose instances go to the simplex (see Instances); an axiom's rule has no
  // source, it is never replaced (ideas/simplify.md, "Plan: axioms as written")
  def from(node: Seqn, axiom: Boolean): Option[Rule] =
    val Seqn(ys, facts) = node
    val marked = facts.lastIndexWhere(fact => fact.concl && fact.isInstanceOf[Fact.Literal])
    val index = if marked >= 0 then marked else facts.lastIndexWhere(_.isInstanceOf[Fact.Literal])
    val conds =
      for case (Fact.Literal(phi, _), i) <- facts.zipWithIndex if i != index
      yield phi
    val nested = facts.exists(_.isInstanceOf[Fact.Node])
    val source = if axiom then None else Some(node)
    if index < 0 || nested
    then None
    else
      val Fact.Literal(phi, _) = facts(index): @unchecked
      val name = "node"
      cuvee.simplify.Simplify.not(phi) match
        case Eq(lhs @ App(_, _, _, args), rhs) if axiom && args.nonEmpty && ys.forall(lhs.free.contains) && !lhs.isArith && lhs != rhs =>
          Some(Rule(name, ys, lhs, rhs, conds, Nil, source))

        case Eq(_, _) =>
          None

        case Not(atom @ App(fun, _, _, args)) if args.nonEmpty && fun != Fun.eq_ && !atom.isComparison && ys.forall(atom.free.contains) =>
          Some(Rule(name, ys, atom, False, conds, Nil, source))

        case atom @ App(fun, _, _, args) if args.nonEmpty && fun != Fun.eq_ && !atom.isComparison && ys.forall(atom.free.contains) =>
          Some(Rule(name, ys, atom, True, conds, Nil, source))

        case _ =>
          None

  // the bindings by which the patterns match the terms, extending `binding`
  def bind(classes: Classes, params: List[Var], pats: List[Expr], exprs: List[Expr], binding: Binding): List[Binding] =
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

  // a parameter binds the term or matches a term of the class of its binding, an application matches the members of
  // the class of the term that apply the same function, anything else, e.g. a variable of an enclosing sequent or a
  // literal, matches the terms of its class
  def bind(classes: Classes, params: List[Var], pat: Expr, expr: Expr, binding: Binding): List[Binding] =
    val Binding(su, unfolded) = binding
    pat match
      case x: Var if params.contains(x) =>
        su.get(x) match
          case None                                      => List(Binding(su + (x -> expr), unfolded))
          case Some(bound) if classes.equal(bound, expr) => List(binding)
          case Some(_)                                   => Nil

      case App(fun, _, _, pats) if pats.nonEmpty =>
        for
          case member @ App(`fun`, _, _, args) <- classes.classOf(expr)
          binding_ <- bind(classes, params, pats, args, Binding(su, unfolded || member != expr))
        yield binding_

      case _ if classes.equal(pat, expr) =>
        List(binding)

      case _ =>
        Nil

  // the parameters of a rule replaced by their bindings, the applications typed again, since the types of the
  // parameters may have type parameters
  def instantiate(state: State, su: Map[Var, Expr], expr: Expr): Expr =
    expr match
      case x: Var =>
        su.getOrElse(x, x)

      case App(fun, _, _, args) =>
        val args_ =
          for arg <- args
          yield instantiate(state, su, arg)
        App(state, fun, args_)

      case _ =>
        Subst.from(su.keys.toList, su.keys.toList.map(su))(expr)

// the rewrite rules by the function at the top of their left-hand sides, in the order in which they are tried
case class Rules(rules: Map[Fun, List[Rule]]):
  def apply(fun: Fun): List[Rule] =
    rules.getOrElse(fun, Nil)

  // the rules with those of further nodes, tried after the others
  def ++(more: List[Rule]): Rules =
    val rules_ =
      more.foldLeft(rules): (rules, rule) =>
        rules + (rule.lhs.fun -> (rules.getOrElse(rule.lhs.fun, Nil) :+ rule))
    Rules(rules_)

  // the rules without those of a node, for the frame of that node
  def without(node: Seqn): Rules =
    val rules_ =
      for (fun, list) <- rules
      yield fun -> list.filter(_.source != Some(node))
    Rules(rules_)

  // the rules without those of the nodes of a sequent, whose rules are replaced when the nodes change
  def without(nodes: Set[Seqn]): Rules =
    val rules_ =
      for (fun, list) <- rules
      yield fun -> list.filter(rule => rule.source.forall(!nodes.contains(_)))
    Rules(rules_)

object Rules:
  // the peephole rules of the theories and the definitions of the functions of a problem (see cuvee.simplify.Rules)
  def apply(state: State): Rules =
    val parent = cuvee.simplify.Rules(state)
    val rules =
      for (fun, list) <- parent.rules
      yield fun -> list.map(Rule.from)
    Rules(rules)
