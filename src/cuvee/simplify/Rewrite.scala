package cuvee.simplify

import cuvee.core._

// the bindings of the variables of a pattern, and whether the pattern matched another member of a class than the
// term itself, i.e. unfolded a definition that the context knows
case class Binding(su: Map[Var, Expr], unfolded: Boolean)

// rewriting by rules modulo the classes of the context: the function at the top of the left-hand side matches the
// term as it is, its arguments match any member of the class of the corresponding argument, e.g. select(store(a, i,
// v), i) the read b[i] under the fact b == a[i := v]; a variable that occurs several times in the left-hand side
// matches terms of one class; a rule that unfolds a definition applies only if its result is no larger than the term,
// e.g. b[i] becomes v above, but writes are not commuted into the definition of an array, which would replace the
// name of the array by its definition
object Rewrite:
  // the instance of the right-hand side of the first rule whose left-hand side matches `expr`, whose bindings are
  // ordered as it requires, and whose conditions hold by `holds`, a rule with conditions only if `conditional`
  def apply(state: State, rules: Rules, classes: Classes, expr: Expr, conditional: Boolean, holds: Expr => Boolean): Option[Expr] =
    expr match
      case App(fun, _, _, args) =>
        val results =
          for
            rule <- rules(fun).iterator
            if conditional || rule.conds.isEmpty
            Binding(su, unfolded) <- bind(classes, rule.lhs.args, args, Binding(Map(), false))
            if rule.ordered.forall((x, y) => Order.less(su(x), su(y)))
            rhs = instantiate(state, su, rule.rhs)
            if !unfolded || Classes.size(rhs) <= Classes.size(expr)
            if rule.conds.forall(cond => holds(instantiate(state, su, cond)))
          yield rhs
        results.nextOption()

      case _ =>
        None

  // the bindings by which the patterns match the terms, extending `binding`
  def bind(classes: Classes, pats: List[Expr], exprs: List[Expr], binding: Binding): List[Binding] =
    (pats, exprs) match
      case (Nil, Nil) =>
        List(binding)

      case (pat :: pats, expr :: exprs) =>
        for
          binding_ <- bind(classes, pat, expr, binding)
          binding__ <- bind(classes, pats, exprs, binding_)
        yield binding__

      case _ =>
        Nil

  // a variable binds the term or matches a term of the class of its binding, an application matches the members of
  // the class of the term that apply the same function, anything else matches itself
  def bind(classes: Classes, pat: Expr, expr: Expr, binding: Binding): List[Binding] =
    val Binding(su, unfolded) = binding
    pat match
      case x: Var =>
        su.get(x) match
          case None                                          => List(Binding(su + (x -> expr), unfolded))
          case Some(bound) if classes.equal(bound, expr) => List(binding)
          case Some(_)                                       => Nil

      case App(fun, _, _, pats) =>
        for
          case member @ App(`fun`, _, _, args) <- classes.classOf(expr)
          binding_ <- bind(classes, pats, args, Binding(su, unfolded || member != expr))
        yield binding_

      case _ if pat == expr =>
        List(binding)

      case _ =>
        Nil

  // the variables of a rule replaced by their bindings, the applications typed again, since the types of the
  // variables of the rule may have parameters
  def instantiate(state: State, su: Map[Var, Expr], expr: Expr): Expr =
    expr match
      case x: Var =>
        su(x)

      case App(fun, _, _, args) =>
        val args_ =
          for arg <- args
          yield instantiate(state, su, arg)
        App(state, fun, args_)

      case _ =>
        expr
