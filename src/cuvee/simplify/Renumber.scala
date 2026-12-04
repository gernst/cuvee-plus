package cuvee.simplify

import cuvee.Error
import cuvee.core._

// the bound variables of a formula in normal form named by their level, the number of variables bound around them on
// the path from the outside, keeping their base name, e.g. forall x₀ y₁. ... exists z₂. ...; siblings reuse levels,
// since they are separate scopes; done once on the first normal form (see Simplify.simplify), after which the binders
// stay where they are as long as the structure of the formula does not change; the formula has no free variables
// (constants are applications), so the names clash with nothing
object Renumber:
  def renumber(phi: Expr): Expr =
    Error.report("free variables in a formula to renumber", phi.free):
      require(phi.free.isEmpty)
    renumber(0, phi)

  // `level` is the number of variables bound around `expr`
  def renumber(level: Int, expr: Expr): Expr =
    expr match
      case Bind(quant, bound, body) =>
        val (bound_, re) = names(level, bound)
        Bind(quant, bound_, renumber(level + bound.length, re(body)))

      case Lam(bound, body, typ) =>
        val (bound_, re) = names(level, bound)
        Lam(bound_, renumber(level + bound.length, re(body)), typ)

      case Let(bound, args, body) =>
        val (bound_, re) = names(level, bound)
        Let(bound_, args.map(renumber(level, _)), renumber(level + bound.length, re(body)))

      // the variables of the combinators of trace equation systems and of the cases of matches keep their names
      case _ =>
        expr.map(renumber(level, _))

  // the variables `xs` bound at `level` named by their levels, and the renaming to them
  def names(level: Int, xs: List[Var]): (List[Var], Subst[Nothing, Var]) =
    val ys = Expr.vars(xs, level)
    (ys, Subst.from(xs, ys))
