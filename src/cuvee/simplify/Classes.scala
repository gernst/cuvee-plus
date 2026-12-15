package cuvee.simplify

import cuvee.core._
import scala.math.Ordering.Implicits.infixOrderingOps

// the classes of the terms that the equations among the facts identify: a persistent union-find over the sides of the
// equations, which are not decomposed; congruence is closed by writing terms bottom-up over the roots of their
// classes, by the simplifier for the terms it builds (see Context.canon) and by the context for the sides it registered
// when a merge retired a root (see Context.close), so that e.g. f(x) and f(y) with x == y meet as f(r); which root of
// two merged classes stays the root is given by orient; disequations and clashes (two literals in one class) are
// checked by the context (see Context.merge)
//
// parent: every registered term maps to the root of its class, which a merge updates for the members of the class it
// merges into another, so that a lookup is one step, as the classes are small;
// members: the members of each class by its root;
// retired: the roots that merges turned into members, newest first, by which the context sees that it must close
case class Classes(parent: Map[Expr, Expr], members: Map[Expr, List[Expr]], retired: List[Expr]):
  // the root of the class of `expr`, itself if it is not registered
  def find(expr: Expr): Expr =
    parent.getOrElse(expr, expr)

  // the members of the class of `expr`, itself if it is not registered
  def classOf(expr: Expr): List[Expr] =
    members.getOrElse(find(expr), List(expr))

  def equal(a: Expr, b: Expr): Boolean =
    a == b || find(a) == find(b)

  // a term as a class of its own
  def add(expr: Expr): Classes =
    if parent.contains(expr)
    then this
    else copy(parent = parent + (expr -> expr), members = members + (expr -> List(expr)))

  // the classes of a and b merged, the root that stays given by orient, whose members come first
  def merge(a: Expr, b: Expr): Classes =
    val classes = add(a).add(b)
    val (child, root) = Classes.orient(classes.find(a), classes.find(b))
    if child == root
    then classes
    else
      classes.copy(
        parent = classes.parent ++ classes.members(child).map(_ -> root),
        members = classes.members - child + (root -> (classes.members(root) ++ classes.members(child))),
        retired = child :: classes.retired
      )

object Classes:
  val empty = Classes(Map(), Map(), Nil)

  // the roots of two classes that are merged, the one whose class is merged into the other's first: the root is the
  // simpler term, as which the other members are written, the one of the lesser rank (see rank), then the smaller one,
  // then the lesser in the order of terms (see Order); since the rank of a term is at least that of its subterms and
  // a term is larger than its subterms, the root does not contain another member of its class, so writing terms over
  // the roots does not loop
  def orient(a: Expr, b: Expr): (Expr, Expr) =
    val weight_a = (rank(a), size(a))
    val weight_b = (rank(b), size(b))
    if weight_a < weight_b || (weight_a == weight_b && Order.less(a, b))
    then (b, a)
    else (a, b)

  // the rank of a term by the theory that can still work on it (ideas/simplify.md, "Plan: the cheap simplifier"):
  // literals 0, variables and constants 1, arithmetic without div and mod 2, arithmetic with div or mod 3, other
  // applications 4, e.g. reads of arrays, which arithmetic does not understand at all; the greatest of the term's own
  // and its subterms', so that it is monotone
  def rank(expr: Expr): Int =
    expr match
      case _: Lit            => 0
      case True | False      => 0
      case _: Var            => 1
      case App(_, _, _, Nil) => 1
      case App(fun, _, _, args) =>
        val own =
          if expr.isArith then 2
          else if fun == Fun.int.div || fun == Fun.int.mod then 3
          else 4
        args.foldLeft(own)((rank, arg) => rank max this.rank(arg))
      case _ => 4

  // the kind of a term for the orientation of equations: a literal, a variable or constant, or another term
  def kind(expr: Expr): Int =
    rank(expr) min 2

  // the number of nodes of the tree of a term
  def size(expr: Expr): Int =
    expr match
      case App(_, _, _, args)  => 1 + args.map(size).sum
      case Distinct(args)      => 1 + args.map(size).sum
      case Is(arg, _)          => 1 + size(arg)
      case As(arg, _)          => 1 + size(arg)
      case Bind(_, _, body)    => 1 + size(body)
      case Lam(_, body, _)     => 1 + size(body)
      case Let(_, args, body)  => 1 + args.map(size).sum + size(body)
      case _                   => 1
