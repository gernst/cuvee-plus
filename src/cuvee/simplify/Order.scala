package cuvee.simplify

import util.Rational
import cuvee.core._
import cuvee.core.Expr.given
import scala.math.Ordering.Implicits.infixOrderingOps

// the order of terms as a reader would sort them, by which the simplifier orders what it may order as it likes: the
// sides of equations (see Simplify.orient), the roots of classes (see Classes.orient), and the arguments that
// ordered rules permute (see Rewrite)
object Order:
  // numbers by their values, variables by their index, the order in which they were bound, so that an equation is
  // solved for the variable bound last, then variables and constants by their names, the digits in them by their
  // values, e.g. i2 before i10, other terms in the order of terms (see Expr.structural)
  def less(a: Expr, b: Expr): Boolean =
    (a, b) match
      case (Lit(n: BigInt, _), Lit(m: BigInt, _))                   => n < m
      case (Lit(n: Rational, _), Lit(m: Rational, _))               => n < m
      case (x: Var, y: Var) if x.name.index != y.name.index         => x.name.index.getOrElse(-1) < y.name.index.getOrElse(-1)
      case (x: Var, y: Var) if x.name != y.name                     => natural(x.name.toString, y.name.toString)
      case (App(f, _, _, Nil), App(g, _, _, Nil)) if f.name != g.name => natural(f.name.toString, g.name.toString)
      case _                                                        => a < b

  val ordering: Ordering[Expr] =
    (a, b) => if a == b then 0 else if less(a, b) then -1 else 1

  // strings compared by their runs of digits and of other characters, the runs of digits by their values
  val runs = "[0-9]+|[^0-9]+".r

  def natural(a: String, b: String): Boolean =
    val as = runs.findAllIn(a).toList
    val bs = runs.findAllIn(b).toList
    val different =
      for
        (x, y) <- as.zip(bs)
        if x != y
      yield
        if x.head.isDigit && y.head.isDigit
        then BigInt(x) < BigInt(y) || (BigInt(x) == BigInt(y) && x < y)
        else x < y
    different.headOption.getOrElse(as.length < bs.length)
