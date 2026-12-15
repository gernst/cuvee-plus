package cuvee.simplify

import cuvee.core._

// the boolean structure of formulas in normal form: a formula is a clause forall xs. ant ==> suc, the conjunction of
// its antecedents implying the disjunction of its succedents, whose literals are atoms and nested clauses; built by
// apply and flattened at the connective that is rebuilt (structure), taken apart by unapply, which assumes that the
// formula is in normal form; the literals of each side are grouped by their theory, as the context groups the facts
object Clause:
  // a clause without succedents is the negation of its antecedents
  def apply(xs: List[Var], ant: List[Expr], suc: List[Expr]): Expr =
    val ant_ = ant.sortBy(group)
    val suc_ = suc.sortBy(group)
    if ant_.isEmpty
    then all(xs, Or(suc_))
    else if suc_.isEmpty
    then all(xs, Not(And(ant_)))
    else all(xs, Imp(And(ant_), Or(suc_)))

  // the theory of a literal, by which the literals of a clause are ordered, keeping their order otherwise: equations,
  // comparisons, other atoms, then quantified formulas and nested clauses; a negated atom, a fact read off a clause
  // (see Simplify.facts), with its atom
  def group(phi: Expr): Int =
    phi match
      case Not(atom) if isAtomic(atom)                                     => group(atom)
      case Eq(_, _)                                                        => 0
      case Ints.lt(_, _) | Ints.le(_, _) | Reals.lt(_, _) | Reals.le(_, _) => 1
      case _ if isAtomic(phi)                                              => 2
      case _                                                               => 3

  // the clause with those of its bound variables x eliminated that are defined by an equation x == t among the
  // antecedents, where t does not mention x: if t is small, so that the clause stays as readable, or if x occurs at
  // most once elsewhere, so that the clause does not grow; a definition by a larger term stays, which the context
  // uses as an equation; none if there is no such definition
  def define(phi: Expr): Option[Expr] =
    phi match
      case Clause(xs, ant, suc) =>
        val (xs_, ant_, suc_) = eliminate(xs, ant, suc)
        if xs_.length < xs.length
        then Some(Clause(xs_, ant_, suc_))
        else None

  // the definitions eliminated one after the other, each substituted into the rest, from which the next is taken
  def eliminate(xs: List[Var], ant: List[Expr], suc: List[Expr]): (List[Var], List[Expr], List[Expr]) =
    val counts = occurrences(ant ++ suc)
    val definitions =
      for
        eq <- ant.iterator
        (x, t) <- definition(xs, eq)
        if small(t) || counts.getOrElse(x, 0) <= 2
      yield (x, t, eq)

    definitions.nextOption() match
      case Some((x, t, eq)) =>
        val su = Subst.from(List(x), List(t))
        eliminate(xs.filter(_ != x), ant.filter(_ != eq).map(su(_)), suc.map(su(_)))

      case None =>
        (xs, ant, suc)

  // the equations among `phis` that define each of the variables `xs` once, by a term over the variables defined before,
  // and the other formulas, if there are such definitions
  def definitions(xs: List[Var], phis: List[Expr]): Option[(List[Expr], List[Expr])] =
    definitions(xs, Nil, phis)

  def definitions(undefined: List[Var], defs: List[Expr], phis: List[Expr]): Option[(List[Expr], List[Expr])] =
    if undefined.isEmpty
    then Some((defs.reverse, phis))
    else
      val next =
        for
          phi <- phis.iterator
          (x, t) <- definition(undefined, phi)
          if (t.free intersect undefined.toSet).isEmpty
        yield (x, phi)
      next.nextOption() match
        case Some((x, phi)) => definitions(undefined.filter(_ != x), phi :: defs, phis.filter(_ != phi))
        case None           => None

  // the bound variable among `xs` and its value that an equation defines
  def definition(xs: List[Var], phi: Expr): Option[(Var, Expr)] =
    phi match
      case Eq(x: Var, t) if xs.contains(x) && !t.free.contains(x) => Some((x, t))
      case Eq(t, x: Var) if xs.contains(x) && !t.free.contains(x) => Some((x, t))
      case _                                                      => None

  // terms of at most `inline` nodes, e.g. a read of an array, an application of a function to constants, or an
  // equation of such terms, which read as well as a variable for them
  def small(expr: Expr): Boolean =
    Classes.size(expr) <= inline

  val inline = 5

  // the number of occurrences of each variable in `exprs`, those below other terms than applications counted twice,
  // i.e. as several, so that x occurs at most once besides its definition if it is counted at most twice
  def occurrences(exprs: List[Expr]): Map[Var, Int] =
    exprs.foldLeft(Map[Var, Int]())(occurrences)

  def occurrences(counts: Map[Var, Int], expr: Expr): Map[Var, Int] =
    expr match
      case x: Var =>
        counts + (x -> (counts.getOrElse(x, 0) + 1))

      case App(_, _, _, args) =>
        args.foldLeft(counts)(occurrences)

      case _ =>
        expr.free.foldLeft(counts)((counts, x) => counts + (x -> (counts.getOrElse(x, 0) + 2)))

  // the bound variables, antecedents, and succedents of a formula in normal form: since literals are atoms, a negation
  // is a clause without succedents, false one without antecedents and succedents, and any other formula, e.g. an atom
  // or a conjunction, is a clause of itself as its only succedent
  def unapply(phi: Expr): Some[(List[Var], List[Expr], List[Expr])] =
    phi match
      case All(xs, body) =>
        val (ant, suc) = parts(body)
        Some((xs, ant, suc))

      case _ =>
        val (ant, suc) = parts(phi)
        Some((Nil, ant, suc))

  // the antecedents and succedents of the body of a clause
  def parts(body: Expr): (List[Expr], List[Expr]) =
    body match
      case False         => (Nil, Nil)
      case Imp(ant, suc) => (And.flatten(ant), Or.flatten(suc))
      case Not(ant)      => (And.flatten(ant), Nil)
      case Or(suc)       => (Nil, suc)
      case _             => (Nil, List(body))

  // atoms are not built by the logical connectives and quantifiers
  def isAtomic(phi: Expr): Boolean =
    phi match
      case True | False | And(_) | Or(_) | Imp(_, _) | Not(_) | Bind(_, _, _) | Let(_, _, _) => false
      case _                                                                                => true

  // a formula whose parts are in normal form as a clause, flattened at the top only, true if it is trivial, factored
  // (see factor)
  def structure(phi: Expr): Expr =
    flatten(phi.free, Nil, List(phi)) match
      case None                 => True
      case Some((xs, ant, suc)) => factor(Clause(xs, ant, suc))

  // the parts common to all conjuncts or disjuncts taken out, as -prove does (prove.Simplify.and): a conjunction of
  // clauses without bound variables whose disjuncts, the negated antecedents and the succedents, have common members,
  // (A || B) && (A || C), is A || (B && C), so that each rest is simplified in the context of the others as literals
  // rather than of an opaque clause, e.g. the conditions of several reads over one write; dually, a clause whose
  // disjuncts are all conjunctions with common conjuncts, (A && B) || (A && C), is A && (B || C)
  def factor(phi: Expr): Expr =
    phi match
      case And(phis) if phis.length >= 2 =>
        val parts = phis.map(disjuncts)
        if parts.forall(_.nonEmpty)
        then
          val lists = parts.flatten
          val common = lists.head.filter(d => lists.tail.forall(_.contains(d)))
          if common.isEmpty
          then phi
          else structure(Or(common :+ And(lists.map(list => Or(list.filterNot(common.contains))))))
        else phi

      case Clause(Nil, ant, suc) if ant.length + suc.length >= 2 =>
        val conjuncts = (ant.map(Simplify.not) ++ suc).map(And.flatten)
        val common = conjuncts.head.filter(c => conjuncts.tail.forall(_.contains(c)))
        if common.isEmpty || conjuncts.forall(_.length == 1)
        then phi
        else structure(And(common :+ Or(conjuncts.map(list => And(list.filterNot(common.contains))))))

      case _ =>
        phi

  // the disjuncts of a clause without bound variables, none for a quantified one
  def disjuncts(phi: Expr): Option[List[Expr]] =
    phi match
      case Clause(Nil, ant, suc) => Some(ant.map(Simplify.not) ++ suc)
      case _                     => None

  // the conjunction exists xs. ant and not suc that `phi` holds, false if it is trivial
  def goal(bound: Set[Var], phi: Expr): Expr =
    if isAtomic(phi)
    then phi
    else
      flatten(bound, List(phi), Nil) match
        case None                 => False
        case Some((xs, ant, suc)) => ex(xs, And(ant ++ suc.map(Not(_))))

  // the quantifiers of clauses and of conjunctions among the succedents, whose bound variables that the body does not
  // mention are dropped, e.g. those of a part of a split quantifier (see flatten)
  def all(xs: List[Var], body: Expr): Expr =
    if xs.isEmpty
    then body
    else
      val free = body.free
      All(xs.filter(free.contains), body)

  def ex(xs: List[Var], body: Expr): Expr =
    if xs.isEmpty
    then body
    else
      val free = body.free
      Ex(xs.filter(free.contains), body)

  // the clause forall xs. pos ==> neg as its bound variables, antecedents, and succedents, None if it is trivially true,
  // flattened at the top only, its atoms and nested clauses taken as they are, which are in normal form already:
  // conjunctions among the antecedents and disjunctions among the succedents are flattened, implications are split,
  // negations move to the other side, also those of atoms, so that the literals are atoms, and keep their order there;
  // comparisons are antecedents only, a < b among the succedents is b <= a among the antecedents; existential
  // quantifiers among the antecedents and universal ones among the succedents bind their variables in the prefix,
  // renamed apart from the variables in scope `bound`, also quantifiers of the other kind whose variables are defined
  // (see Defined); a universal quantifier distributes over a conjunction among the antecedents, an existential one
  // over a disjunction among the succedents; let among the antecedents is exists xs. xs = args and body, and among the
  // succedents forall xs. xs = args ==> body
  def flatten(bound: Set[Var], pos: List[Expr], neg: List[Expr]): Option[(List[Var], List[Expr], List[Expr])] =
    (pos, neg) match
      case (Nil, Nil)      => Some((Nil, Nil, Nil))
      case (False :: _, _) => None
      case (_, True :: _)  => None

      case (True :: pos, neg)      => flatten(bound, pos, neg)
      case (And(phis) :: pos, neg) => flatten(bound, phis ++ pos, neg)

      case (pos, False :: neg)         => flatten(bound, pos, neg)
      case (pos, Imp(phi, psi) :: neg) => flatten(bound, pos :+ phi, psi :: neg)
      case (pos, Or(phis) :: neg)      => flatten(bound, pos, phis ++ neg)

      case (Not(phi) :: pos, neg) => flatten(bound, pos, neg :+ phi)
      case (pos, Not(phi) :: neg) => flatten(bound, pos :+ phi, neg)

      case (pos, Ints.lt(a, b) :: neg)  => flatten(bound, pos :+ Ints.le(b, a), neg)
      case (pos, Reals.lt(a, b) :: neg) => flatten(bound, pos :+ Reals.le(b, a), neg)
      case (pos, Ints.le(a, b) :: neg)  => flatten(bound, pos :+ Ints.lt(b, a), neg)
      case (pos, Reals.le(a, b) :: neg) => flatten(bound, pos :+ Reals.lt(b, a), neg)

      case (Let(xs, args, body) :: pos, neg) =>
        val (xs_, body_) = avoid(bound ++ args.free, xs, body)
        flatten(bound, Ex(xs_, And(Eq(xs_, args) :+ body_)) :: pos, neg)

      case (pos, Let(xs, args, body) :: neg) =>
        val (xs_, body_) = avoid(bound ++ args.free, xs, body)
        flatten(bound, pos, All(xs_, Imp(And(Eq(xs_, args)), body_)) :: neg)

      case (All(xs, And(phis)) :: pos, neg) =>
        flatten(bound, phis.map(All(xs, _)) ++ pos, neg)

      case (pos, Ex(xs, Or(phis)) :: neg) =>
        flatten(bound, pos, phis.map(Ex(xs, _)) ++ neg)

      case (Defined(All, xs, defs, rest) :: pos, neg) =>
        flatten(bound, Ex(xs, And(defs :+ rest)) :: pos, neg)

      case (pos, Defined(Ex, xs, defs, rest) :: neg) =>
        flatten(bound, pos, All(xs, Imp(And(defs), rest)) :: neg)

      case (Ex(xs, phi) :: pos, neg) =>
        val (xs_, phi_) = avoid(bound, xs, phi)
        for (ys, ant, suc) <- flatten(bound ++ xs_, phi_ :: pos, neg)
        yield (xs_ ++ ys, ant, suc)

      case (pos, All(xs, phi) :: neg) =>
        val (xs_, phi_) = avoid(bound, xs, phi)
        for (ys, ant, suc) <- flatten(bound ++ xs_, pos, phi_ :: neg)
        yield (xs_ ++ ys, ant, suc)

      case (phi :: pos, neg) =>
        for (ys, ant, suc) <- flatten(bound, pos, neg)
        yield (ys, phi :: ant, suc)

      case (Nil, phi :: neg) =>
        goal(bound, phi) match
          case `phi` =>
            for (ys, ant, suc) <- flatten(bound, Nil, neg)
            yield (ys, ant, phi :: suc)

          case phi_ =>
            flatten(bound, Nil, phi_ :: neg)

  // the bound variables `xs` renamed apart from the variables in scope
  def avoid(bound: Set[Var], xs: List[Var], body: Expr): (List[Var], Expr) =
    val (xs_, su) = Subst.rename(xs, bound)
    (xs_, su(body))

// a quantifier whose variables are defined by equations (see Clause.definitions), among the antecedents of its body
// if it is universal, among its conjuncts if it is existential, e.g. that of a let: since the definitions have
// exactly one solution, forall xs. defs && ant ==> suc is exists xs. defs && (ant ==> suc), and exists xs. defs &&
// rest is forall xs. defs ==> rest, which the clauses flatten into their prefix where the other quantifier is not
object Defined:
  def unapply(phi: Expr): Option[(Quant, List[Var], List[Expr], Expr)] =
    phi match
      case All(xs, body) =>
        val (ant, suc) = Clause.parts(body)
        for (defs, others) <- Clause.definitions(xs, ant)
        yield (All, xs, defs, Clause(Nil, others, suc))

      case Ex(xs, body) =>
        for (defs, others) <- Clause.definitions(xs, And.flatten(body))
        yield (Ex, xs, defs, And(others))

      case _ =>
        None
