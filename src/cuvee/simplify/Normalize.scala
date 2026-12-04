package cuvee.simplify

import util.Name

import cuvee.core._

// the first, context-free phase of the simplifier: formulas in normal form, clauses forall xs. antecedents ==>
// succedents (after prove.Normalize, copied, not shared): conjunctions among the antecedents and disjunctions among
// the succedents are flattened, implications are split, negations move to the other side, also those of atoms, so that the literals are atoms,
// existential quantifiers among the antecedents and universal quantifiers among the succedents bind their variables
// in the prefix, let among the antecedents is exists xs. xs = args and body, and among the succedents forall xs.
// xs = args ==> body, such that its bindings are equations like any other; the antecedents are normalized as clauses
// themselves, the succedents as conjunctions exists ys. a and not s; comparisons are < and <= only, and they are
// antecedents only, a comparison among the succedents being its negation among the antecedents, e.g. a < b is b <= a
// ==> false (see flatten); the formula is equivalent to the result
object Normalize:
  def normalize(phi: Expr): Expr =
    sequent(phi.free, phi)

  // atoms are not built by the logical connectives and quantifiers
  def isAtomic(phi: Expr): Boolean =
    phi match
      case True | False | And(_) | Or(_) | Imp(_, _) | Not(_) | Bind(_, _, _) | Let(_, _, _) => false
      case _                                                                                => true

  // the clause of `phi`, true if it is trivial; a literal, too, is a succedent, e.g. the clause of a < b is b <= a ==>
  // false (literals among the antecedents do not pass here, see flatten)
  def sequent(bound: Set[Var], phi: Expr): Expr =
    flatten(bound, Nil, List(phi)) match
      case None                 => True
      case Some((xs, ant, suc)) => clause(xs, ant, suc)

  // the conjunction exists xs. ant and not suc that `phi` holds, false if it is trivial; the negated conjuncts of `phi`
  // are moved to the front of the succedents one by one (see flatten), so they are reversed back into their order,
  // otherwise e.g. !(a && b) && !(c && d) would come back as !(c && d) && !(a && b) and be flattened again without end
  def goal(bound: Set[Var], phi: Expr): Expr =
    if isAtomic(phi)
    then literal(phi)
    else
      flatten(bound, List(phi), Nil) match
        case None                 => False
        case Some((xs, ant, suc)) => ex(xs, And(ant ++ suc.reverse.map(Not(_))))

  // a clause without succedents is the negation of its antecedents
  def clause(xs: List[Var], ant: List[Expr], suc: List[Expr]): Expr =
    if ant.isEmpty
    then all(xs, Or(suc))
    else if suc.isEmpty
    then all(xs, Not(And(ant)))
    else all(xs, Imp(And(ant), Or(suc)))

  // the quantifiers of clauses and of conjunctions among the succedents, whose bound variables that the body does not
  // mention are dropped, e.g. those of a part of a split quantifier (see flatten)
  def all(xs: List[Var], body: Expr): Expr =
    All(xs.filter(body.free.contains), body)

  def ex(xs: List[Var], body: Expr): Expr =
    Ex(xs.filter(body.free.contains), body)

  // the clause forall xs. pos ==> neg as its bound variables, antecedents, and succedents, None if it is trivially true;
  // `bound` are the variables in scope, which the variables of the prefix are renamed apart from
  def flatten(bound: Set[Var], pos: List[Expr], neg: List[Expr]): Option[(List[Var], List[Expr], List[Expr])] =
    (pos, neg) match
      case (Nil, Nil)          => Some((Nil, Nil, Nil))
      case (False :: _, _)     => None
      case (_, True :: _)      => None

      case (True :: pos, neg)      => flatten(bound, pos, neg)
      case (And(phis) :: pos, neg) => flatten(bound, phis ++ pos, neg)

      case (pos, False :: neg)         => flatten(bound, pos, neg)
      case (pos, Imp(phi, psi) :: neg) => flatten(bound, pos :+ phi, psi :: neg)
      case (pos, Or(phis) :: neg)      => flatten(bound, pos, phis ++ neg)

      // negations move to the other side, also those of atoms (see literal)
      case (Not(phi) :: pos, neg) => flatten(bound, pos, phi :: neg)
      case (pos, Not(phi) :: neg) => flatten(bound, pos :+ phi, neg)

      // comparisons are < and <=, and antecedents only: a < b among the succedents is b <= a among the antecedents;
      // their form and side are decided here, the rules on their terms in literal
      case (Ints.gt(a, b) :: pos, neg)  => flatten(bound, Ints.lt(b, a) :: pos, neg)
      case (Reals.gt(a, b) :: pos, neg) => flatten(bound, Reals.lt(b, a) :: pos, neg)
      case (Ints.ge(a, b) :: pos, neg)  => flatten(bound, Ints.le(b, a) :: pos, neg)
      case (Reals.ge(a, b) :: pos, neg) => flatten(bound, Reals.le(b, a) :: pos, neg)

      case (pos, Ints.gt(a, b) :: neg)  => flatten(bound, pos, Ints.lt(b, a) :: neg)
      case (pos, Reals.gt(a, b) :: neg) => flatten(bound, pos, Reals.lt(b, a) :: neg)
      case (pos, Ints.ge(a, b) :: neg)  => flatten(bound, pos, Ints.le(b, a) :: neg)
      case (pos, Reals.ge(a, b) :: neg) => flatten(bound, pos, Reals.le(b, a) :: neg)

      case (pos, Ints.lt(a, b) :: neg)  => flatten(bound, pos :+ Ints.le(b, a), neg)
      case (pos, Reals.lt(a, b) :: neg) => flatten(bound, pos :+ Reals.le(b, a), neg)
      case (pos, Ints.le(a, b) :: neg)  => flatten(bound, pos :+ Ints.lt(b, a), neg)
      case (pos, Reals.le(a, b) :: neg) => flatten(bound, pos :+ Reals.lt(b, a), neg)

      // the bindings of let are equations, renamed apart from the variables of its arguments
      case (Let(xs, args, body) :: pos, neg) =>
        val (xs_, body_) = avoid(bound ++ args.free, xs, body)
        flatten(bound, Ex(xs_, And(Eq(xs_, args) :+ body_)) :: pos, neg)

      case (pos, Let(xs, args, body) :: neg) =>
        val (xs_, body_) = avoid(bound ++ args.free, xs, body)
        flatten(bound, pos, All(xs_, Imp(And(Eq(xs_, args)), body_)) :: neg)

      // a universal quantifier distributes over a conjunction among the antecedents, an existential one over a
      // disjunction among the succedents (the variables that a part does not mention are dropped by sequent and goal)
      case (All(xs, And(phis)) :: pos, neg) =>
        flatten(bound, phis.map(All(xs, _)) ++ pos, neg)

      case (pos, Ex(xs, Or(phis)) :: neg) =>
        flatten(bound, pos, phis.map(Ex(xs, _)) ++ neg)

      case (Ex(xs, phi) :: pos, neg) =>
        val (xs_, phi_) = avoid(bound, xs, phi)
        for (ys, ant, suc) <- flatten(bound ++ xs_, phi_ :: pos, neg)
        yield (xs_ ++ ys, ant, suc)

      case (pos, All(xs, phi) :: neg) =>
        val (xs_, phi_) = avoid(bound, xs, phi)
        for (ys, ant, suc) <- flatten(bound ++ xs_, pos, phi_ :: neg)
        yield (xs_ ++ ys, ant, suc)

      // atoms among the antecedents are normalized by their rules, and flattened again if they change
      case (phi :: pos, neg) if isAtomic(phi) =>
        literal(phi) match
          case `phi` =>
            for (ys, ant, suc) <- flatten(bound, pos, neg)
            yield (ys, phi :: ant, suc)

          case phi_ =>
            flatten(bound, phi_ :: pos, neg)

      // other antecedents are normalized as clauses, which are flattened again if they change
      case (phi :: pos, neg) =>
        sequent(bound, phi) match
          case `phi` =>
            for (ys, ant, suc) <- flatten(bound, pos, neg)
            yield (ys, phi :: ant, suc)

          case phi_ =>
            flatten(bound, phi_ :: pos, neg)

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

  // the context-free rules of an atom among the antecedents or succedents, by the kind of the expression, each in a
  // helper of its own; negations and the forms of comparisons are taken care of by flatten; the result is flattened
  // again if it differs, so the rules must be a normal form, i.e. applying them again changes nothing, and may give
  // true, false, or a formula built by the connectives
  def literal(phi: Expr): Expr =
    phi match
      case Eq(left, right) =>
        eq(left, right)

      case Distinct(exprs) =>
        distinct(exprs)

      case Ints.lt(left, right) =>
        lt(left, right)

      case Reals.lt(left, right) =>
        lt(left, right)

      case Ints.le(left, right) =>
        le(left, right)

      case Reals.le(left, right) =>
        le(left, right)

      case Is(expr, fun) =>
        is(expr, fun)

      case Old(expr) =>
        old(expr)

      case Prop(op, args) =>
        prop(op, args)

      case Note(expr, attrs) =>
        note(expr, attrs)

      case Eps(updates) =>
        eps(updates)

      case App(fun, inst, typ, args) =>
        app(fun, inst, typ, args)

      case _ =>
        phi

  // left < right on Int or Real, by the type of the sides
  def lt(left: Expr, right: Expr): Expr =
    if left.typ == Sort.int
    then Ints.lt(left, right)
    else Reals.lt(left, right)

  // left <= right on Int or Real, by the type of the sides
  def le(left: Expr, right: Expr): Expr =
    if left.typ == Sort.int
    then Ints.le(left, right)
    else Reals.le(left, right)

  def eq(left: Expr, right: Expr): Expr =
    Eq(left, right)

  def distinct(exprs: List[Expr]): Expr =
    Distinct(exprs)

  def is(expr: Expr, fun: Fun): Expr =
    Is(expr, fun)

  def old(expr: Expr): Expr =
    Old(expr)

  def prop(op: Name, args: List[Expr]): Expr =
    Prop(op, args)

  def note(expr: Expr, attrs: Attrs): Expr =
    Note(expr, attrs)

  // a choice of formulas, the update of a trace of Bool
  def eps(updates: List[Upd]): Expr =
    Eps(updates)

  // the other applications, e.g. comparisons and predicates
  def app(fun: Fun, inst: List[Type], typ: Type, args: List[Expr]): Expr =
    App(fun, inst, typ, args)
