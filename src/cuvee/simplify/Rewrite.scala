package cuvee.simplify

import cuvee.core._

// the instances of rules, whose matching is that of Matching and whose conditions the simplifier decides (see
// Simplify.rewrite)
object Rewrite:
  // the variables of a rule replaced by their bindings, the applications typed again, since the types of the
  // variables of the rule may have parameters; variables that are not bound stay, e.g. those of the goal in a rule of
  // one of its facts
  def instantiate(state: State, su: Map[Var, Expr], expr: Expr): Expr =
    expr match
      case x: Var =>
        su.getOrElse(x, x)

      case App(fun, _, _, args) if args.nonEmpty =>
        val args_ =
          for arg <- args
          yield instantiate(state, su, arg)
        App(state, fun, args_)

      case App(_, _, _, Nil) | _: Lit | True | False =>
        expr

      case _ =>
        val xs = su.keys.toList
        Subst.from(xs, xs.map(su))(expr)
