package cuvee.simplify.seqn

import util.Constraint
import util.Rational
import cuvee.core._
import cuvee.core.Expr.given
import cuvee.simplify.Classes
import cuvee.simplify.Comparison
import cuvee.simplify.Poly
import scala.math.Ordering.Implicits.seqOrdering

// what is known in a frame (ideas/simplify.md, "Layers"): the units in normal form by their theory, equations in
// classes, comparisons and equations of arithmetic in the simplex, other literals by lookup; `solutions` are the
// equations of arithmetic solved for their greatest variable or constant, substituted inside arithmetic, each with
// the literal it came from, so that printing that literal does not use it (see Frame.print); `nodes` are the nodes
// known, by lookup; `rules` the rewrite rules of the prelude and of the nodes, `instances` the theory of instances;
// `conflict` records two facts outside the simplex that contradict each other; `scope` are the free variables,
// apart from which bound variables are renamed; `users` are the use lists of congruence closure: the registered terms of
// the classes by their proper subterms, so that a merge visits only the terms that contain a member whose root it
// changed (see close); a persistent value, which a nested frame extends, every operation updating it by what it adds
case class Theories(
    classes: Classes,
    users: Map[Expr, Set[Expr]],
    linear: Simplex[List[Expr]],
    literals: Set[Expr],
    nodes: Set[Seqn],
    solutions: Map[Expr, (Expr, Expr)],
    rules: Rules,
    instances: Instances,
    conflict: Boolean,
    scope: Set[Var]
):
  // the theories in which units and nodes of a generation hold, closed if they retired roots of classes, with the
  // instances that they trigger, and the pending instances that they decide retried; the nodes are axioms if `axiom`
  // (see Rule.from), whose rules have no source, and an axiom that is the rule of an equation gives no instances: they
  // would be equations that the classes orient by their own order, against the rule (int_2_U(m) = u for the rule
  // int_2_U(U_2_int(x)) → x and m = U_2_int(u)); a node without variables gives no instances, the rounds simplify it
  // (a ==> b becomes the unit b once a holds), so that what it gives is a fact, not knowledge that it would find again
  // when it is simplified itself
  def assume(units: List[Expr], nodes: List[Seqn], generation: Int, axiom: Boolean): Theories =
    val added = units.foldLeft(this)(_.include(_))
    val ruled =
      for node <- nodes
      yield node -> Rule.from(node, axiom)
    val rules_ =
      for
        case (_, Some(rule)) <- ruled
      yield rule
    val instantiated =
      for
        (node, found) <- ruled
        if !found.exists(rule => rule.rhs != True && rule.rhs != False)
      yield node
    val plain =
      for node <- nodes
      yield node.plain
    val known = added.copy(nodes = added.nodes ++ plain, rules = added.rules ++ rules_)
    val closed =
      if known.classes.retired eq classes.retired
      then known
      else known.close(classes)
    val merged = closed.merged(classes)
    val matched =
      closed.instances
        .assume(closed.classes, units, instantiated, generation, !axiom)
        .merged(closed.classes, merged)
    // only new units and merges decide literals that were open before, those that mention their terms (see
    // Instances.retry)
    val keys = merged ++ Instances.keys(units)
    val instances_ =
      if keys.isEmpty
      then matched
      else matched.retry(keys, closed.decides)
    closed.copy(instances = instances_)

  // whether the theories decide a literal of a pending instance, a cheap lookup before it is simplified again (see
  // Instances.retry): the literal, or the test of a conditional, written over the roots, is implied or denied
  def decides(phi: Expr): Boolean =
    val atom =
      phi match
        case Ite(test, _, _) => test
        case _               => phi
    val normal =
      atom match
        case Not(inner) => cuvee.simplify.Simplify.not(normalize(inner))
        case _          => normalize(atom)
    implied(normal) || denied(normal)

  // the members of the classes that merged since `before`, whose roots it retired
  def merged(before: Classes): Set[Expr] =
    val members =
      for
        root <- Theories.retired(classes.retired, before.retired)
        member <- classes.classOf(root)
      yield member
    members.toSet

  // the members whose roots changed since `before`, of the classes merged since then
  def changed(before: Classes): Set[Expr] =
    for
      member <- merged(before)
      if before.find(member) != classes.find(member)
    yield member

  // the theories that know the terms of literals, without assuming them, e.g. those of a sequent simplified in them,
  // only those whose variables are in scope: a term with a variable bound by a nested node is no term of this frame,
  // and an instance at it would let the node see its own instance; these theories themselves if the terms are known
  // already, so that they stay the same object
  def know(literals: List[Expr], generation: Int): Theories =
    val instances_ = instances.know(classes, literals, generation, scope)
    if instances_ eq instances then this else copy(instances = instances_)

  // the variables bound by a sequent, which enter the scope
  def bind(xs: List[Var]): Theories =
    copy(scope = scope ++ xs)

  // the theories without the rewrite and forward rules of a node and without the node among those known, for the
  // frame of that node, which would otherwise rewrite, instantiate, or find itself (ideas/simplify.md, "Rules")
  def without(node: Seqn): Theories =
    copy(nodes = nodes - node.plain, rules = rules.without(node), instances = instances.without(node))

  // the theories in which a formula holds, by its facts (see Seqn.facts), whose variables are fresh, e.g. the test
  // of a conditional in its branch
  def assume(phi: Expr): Theories =
    val (xs, facts) = Seqn.facts(scope, phi, false)
    val units =
      for case Fact.Literal(psi, _) <- facts
      yield psi
    val nodes =
      for case Fact.Node(seqn, _) <- facts
      yield seqn
    bind(xs).assume(units, nodes, 0, false)

  // the theories in which a formula fails
  def deny(phi: Expr): Theories =
    assume(Not(phi))

  // a literal by its theory: an equation merges the classes of its sides, written over the roots of the classes (see
  // normalize), so that a chain of definitions is followed (see close); two different literals in one class
  // contradict each other, as does a disequation of terms in one class; a literal contradicts its negation and false
  def include(phi: Expr): Theories =
    val added = copy(scope = scope ++ phi.free)
    phi match
      case Eq(left, right) =>
        val left_ = added.normalize(left)
        val right_ = added.normalize(right)
        val merged = added.merge(left_, right_)
        Ring(left.typ) match
          case Some(ring) =>
            val lower = Poly.constraint(ring, left, right, false)
            val upper = Poly.constraint(ring, right, left, false)
            val found = cuvee.simplify.Context.solution(left_, right_) ++ cuvee.simplify.Context.solution(right_, left_)
            val solutions_ =
              found.foldLeft(solutions): (solutions, pair) =>
                val (x, t) = pair
                solutions + (x -> (t, phi))
            merged.copy(linear = added.constrain(List(lower, upper)), solutions = solutions_)

          case None =>
            merged

      case Comparison(con) =>
        added.copy(linear = added.constrain(List(con))).fixed(phi)

      case Not(Eq(left, right)) =>
        val conflict_ = conflict || classes.equal(left, right) || literals.contains(Eq(left, right))
        added.copy(literals = literals + phi, conflict = conflict_)

      case Not(atom) =>
        val conflict_ = conflict || literals.contains(atom)
        added.copy(literals = literals + phi, conflict = conflict_)

      case _ =>
        val conflict_ = conflict || phi == False || literals.contains(Not(phi))
        added.copy(literals = literals + phi, conflict = conflict_)

  // the equation of the linear part of a comparison if its bounds meet, e.g. i = 100000 by i <= 100000 and 99999 < i
  // on Int, which the classes and the solutions then use
  def fixed(phi: Expr): Theories =
    phi match
      case Comparison(con) if con.form.coeffs.nonEmpty =>
        val (lin, negated) = Simplex.linear(con.form)
        linear.bounds(lin) match
          case (Some(lower), Some(upper)) if lower == upper && lower.d.isZero =>
            val value = if negated then -lower.c else lower.c
            val ring = Ring(lin.keys.head.head.typ).get
            val monos =
              for (factors, coeff) <- con.form.coeffs.toList
              yield (coeff, factors)
            Poly.eq(ring, Poly.normalize((-value, monos))) match
              case eq @ Eq(_, _) => include(eq)
              case _             => this

          case _ =>
            this

      case _ =>
        this

  // the simplex with constraints added, and the facts of arithmetic on their atoms (see Context.bounds)
  def constrain(cons: List[Constraint[List[Expr]]]): Simplex[List[Expr]] =
    linear.add(cons.flatMap(cuvee.simplify.Context.bounds) ++ cons)

  // whether the simplex implies a constraint, given the facts of arithmetic on its atoms
  def entails(con: Constraint[List[Expr]]): Boolean =
    linear.add(cuvee.simplify.Context.bounds(con)).implied(con)

  // the root of the class of a term, as which the theories write it
  def canon(expr: Expr): Expr =
    classes.find(expr)

  // the solution of a variable or constant of arithmetic, unless it has a literal value, which is its root, or it
  // came from `except`, the literal being printed (see Frame.print)
  def solution(expr: Expr, except: Option[Expr]): Option[Expr] =
    canon(expr) match
      case Lit(_, _) => None
      case root =>
        solutions.get(root) match
          case Some((t, source)) if !except.contains(source) => Some(t)
          case _                                            => None

  // a term written over the roots of the classes bottom-up, arithmetic in normal form again where a root replaced a
  // part of it
  def normalize(expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if args.nonEmpty =>
        val args_ =
          for arg <- args
          yield normalize(arg)
        val expr_ = App(fun, inst, typ, args_)
        if args_ != args && expr_.isArith
        then canon(cuvee.simplify.Simplify.arith(fun, inst, typ, args_))
        else canon(expr_)

      case _ =>
        canon(expr)

  // the classes of two terms merged, which contradicts the theories if their roots are two different literals
  // the sides that are new to the classes are registered in the use lists by their proper subterms
  def merge(left: Expr, right: Expr): Theories =
    val conflict_ = conflict || clash(classes.find(left), classes.find(right))
    val users_ =
      for
        side <- List(left, right).distinct
        if !classes.parent.contains(side)
      yield side
    copy(classes = classes.merge(left, right), users = users_.foldLeft(users)(Theories.use), conflict = conflict_)

  // the registered terms that contain a member whose root changed since `before` written over the roots again, each
  // merged with what it becomes, until no term changes, so that the facts are followed transitively, e.g. y = x + 1 and
  // x = 3 give y the root 4; the use lists find these terms, the others are written as before; each merge reduces the
  // number of classes, so this terminates
  def close(before: Classes): Theories =
    val affected =
      for
        member <- changed(before)
        expr <- users.getOrElse(member, Set())
      yield expr
    val pairs =
      for
        expr <- affected.toList
        expr_ = normalize(expr)
        if !classes.equal(expr, expr_)
      yield (expr, expr_)

    if pairs.isEmpty
    then this
    else pairs.foldLeft(this)((theories, pair) => theories.merge(pair._1, pair._2)).close(classes)

  // whether two classes that are merged have different literals as their roots
  def clash(left: Expr, right: Expr): Boolean =
    (left, right) match
      case (Lit(_, _), Lit(_, _)) => left != right
      case _                      => false

  // whether a literal holds, also if the theories are inconsistent: an equation of terms of one class, or of
  // arithmetic that the simplex implies in both directions, a comparison that the simplex implies, a disequation of
  // arithmetic that the simplex implies in one direction, another literal by lookup
  def implied(phi: Expr): Boolean =
    inconsistent || {
      phi match
        case True =>
          true

        case Eq(left, right) =>
          classes.equal(left, right) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, false))
                && entails(Poly.constraint(ring, right, left, false))

              case None =>
                false
          }

        case Not(Eq(left, right)) =>
          literals.contains(phi) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, true))
                || entails(Poly.constraint(ring, right, left, true))

              case None =>
                false
          }

        case Comparison(con) =>
          entails(con)

        case _ =>
          literals.contains(phi)
    }

  // whether a literal fails, also if the theories are inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || implied(cuvee.simplify.Simplify.not(phi))

  // whether a node, as a fact, is known
  def implied(seqn: Seqn): Boolean =
    inconsistent || nodes.contains(seqn.plain)

  // whether the other units imply a unit among them (ideas/simplify.md, step 5): a comparison by the bound that it
  // gives removed (see Simplex.redundant), another literal looked up without it; equations are printed from the
  // classes, which need no check (see Frame.print)
  def redundant(phi: Expr): Boolean =
    phi match
      case Comparison(con) =>
        linear.add(cuvee.simplify.Context.bounds(con)).redundant(con)

      case Eq(_, _) =>
        false

      case _ =>
        copy(literals = literals - phi).implied(phi)

  // the theories without a unit that is printed as redundant, so that units that imply each other are not each dropped
  // by the other (see Frame.print): a comparison removed from the simplex, another literal from the lookup; equations
  // are never redundant, since they are printed from the classes
  def drop(phi: Expr): Theories =
    phi match
      case Comparison(con) =>
        linear.remove(con) match
          case Some(linear_) => copy(linear = linear_)
          case None          => this

      case Eq(_, _) =>
        this

      case _ =>
        copy(literals = literals - phi)

  // checked once per value: a disequation of terms in one class is checked here, not at each merge
  lazy val inconsistent: Boolean =
    conflict || linear.inconsistent || literals.exists:
      case Not(Eq(left, right)) => classes.equal(left, right)
      case _                    => false

object Theories:
  val empty =
    Theories(Classes.empty, Map(), Simplex.empty, Set(), Set(), Map(), Rules(Map()), Instances.empty, false, Set())

  // the roots retired since `before`, newest first: the list of retired roots is persistent and grows at its front,
  // so those of `before` are a tail of it, found by identity in time proportional to the new ones
  def retired(roots: List[Expr], before: List[Expr]): List[Expr] =
    if (roots eq before) || roots.isEmpty
    then Nil
    else roots.head :: retired(roots.tail, before)

  // the use lists with a registered term under each of its proper subterms
  def use(users: Map[Expr, Set[Expr]], term: Expr): Map[Expr, Set[Expr]] =
    val subterms =
      term match
        case App(_, _, _, args) => args.flatMap(cuvee.simplify.Simplify.subterms).distinct
        case _                  => Nil
    subterms.foldLeft(users): (users, subterm) =>
      users + (subterm -> (users.getOrElse(subterm, Set()) + term))
