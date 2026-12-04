package cuvee.simplify

import cuvee.core._

// a formula in sequent normal form: a literal or a sequent
sealed trait Prop

// a literal, an atomic formula or its negation, never true or false (see Top and Bot)
case class Atom(phi: Expr) extends Prop

// the sequent forall bound. assms ==> concls, where the assumptions are literals and nested sequents, and the
// conclusions are a disjunction of alternatives (see Concl), none for false
case class Goal(bound: List[Var], assms: List[Prop], concls: List[Concl]) extends Prop

// an alternative among the conclusions of a sequent, exists bound. props₁ && ... && propsₙ, where a plain literal is an
// alternative without bound variables and with a single conjunct
case class Concl(bound: List[Var], props: List[Prop])

// false, the sequent without conclusions; the trivial sequents are normalized into Top and Bot (see Goal.flatten), so
// that true and false are never atoms
object Bot extends Goal(Nil, Nil, Nil)

// true, the sequent whose single alternative is the empty conjunction
object Top extends Goal(Nil, Nil, List(Concl(Nil, Nil)))

object Prop:
  // whether a formula is a literal, an atomic formula or its negation
  def literal(phi: Expr): Boolean =
    phi match
      case Not(psi) => atomic(psi)
      case _        => atomic(phi)

  // atoms are not built by the logical connectives, quantifiers, and let; an ite of formulas is an atom
  def atomic(phi: Expr): Boolean =
    phi match
      case True | False | And(_) | Or(_) | Imp(_, _) | Not(_) | Bind(_, _, _) | Let(_, _, _) => false
      case _                                                                                => true

object Goal:
  // a formula as a sequent, renamed apart from its free variables, not yet flattened (see flatten, the first step of
  // the simplifier)
  def from(phi: Expr): Goal =
    val (_, goal) = from(phi.free, Nil, Nil, Nil, Nil, List(phi))
    goal

  // the variables in scope `avoid` extended by all variables bound in the sequent, and the sequent with the formulas
  // `pos` added to its assumptions and the formulas `neg` to its conclusions so far; its bound variables are renamed
  // apart from those in scope, so that they are distinct (see flatten); negations move a formula to the other side,
  // except those of atoms, which are literals where they occur; existential quantifiers among the assumptions and
  // universal ones among the conclusions bind in the prefix; let binds its variables by equations; the other formulas
  // are nested sequents among the assumptions and alternatives among the conclusions; nothing is cancelled out here
  def from(
      avoid: Set[Var],
      bound: List[Var],
      assms: List[Prop],
      concls: List[Concl],
      pos: List[Expr],
      neg: List[Expr]
  ): (Set[Var], Goal) =
    (pos, neg) match
      case (Nil, Nil) =>
        (avoid, Goal(bound, assms, concls))

      // the assumptions

      case (True :: pos, neg) =>
        from(avoid, bound, assms, concls, pos, neg)

      case (False :: _, _) =>
        (avoid, Top)

      // a negated atom stays a literal among the assumptions (see below)
      case (Not(phi) :: pos, neg) if !Prop.atomic(phi) =>
        from(avoid, bound, assms, concls, pos, phi :: neg)

      case (And(phis) :: pos, neg) =>
        from(avoid, bound, assms, concls, phis ++ pos, neg)

      case (Ex(xs, body) :: pos, neg) =>
        val (xs_, re) = Subst.rename(xs, avoid)
        from(avoid ++ xs_, bound ++ xs_, assms, concls, re(body) :: pos, neg)

      case (Let(xs, args, body) :: pos, neg) =>
        val (xs_, re) = Subst.rename(xs, avoid ++ args.free)
        from(avoid, bound, assms, concls, Ex(xs_, And(Eq(xs_, args) :+ re(body))) :: pos, neg)

      case (phi :: pos, neg) if Prop.literal(phi) =>
        from(avoid, bound, assms :+ Atom(phi), concls, pos, neg)

      // a disjunction, an implication, or a universal quantifier: the sequent with the formula as its conclusion
      case (phi :: pos, neg) =>
        val (avoid_, goal) = from(avoid, Nil, Nil, Nil, Nil, List(phi))
        from(avoid_, bound, assms :+ goal, concls, pos, neg)

      // the conclusions

      case (Nil, False :: neg) =>
        from(avoid, bound, assms, concls, Nil, neg)

      case (Nil, True :: _) =>
        (avoid, Top)

      // a negated atom stays a literal among the conclusions (see below)
      case (Nil, Not(phi) :: neg) if !Prop.atomic(phi) =>
        from(avoid, bound, assms, concls, List(phi), neg)

      case (Nil, Or(phis) :: neg) =>
        from(avoid, bound, assms, concls, Nil, phis ++ neg)

      case (Nil, Imp(left, right) :: neg) =>
        from(avoid, bound, assms, concls, List(left), right :: neg)

      case (Nil, All(xs, body) :: neg) =>
        val (xs_, re) = Subst.rename(xs, avoid)
        from(avoid ++ xs_, bound ++ xs_, assms, concls, Nil, re(body) :: neg)

      case (Nil, Let(xs, args, body) :: neg) =>
        val (xs_, re) = Subst.rename(xs, avoid ++ args.free)
        from(avoid, bound, assms, concls, Nil, All(xs_, Imp(And(Eq(xs_, args)), re(body))) :: neg)

      case (Nil, phi :: neg) if Prop.literal(phi) =>
        from(avoid, bound, assms, concls :+ Concl(Nil, List(Atom(phi))), Nil, neg)

      // a conjunction or an existential quantifier: the alternative is the negation of the sequent with the formula as
      // its assumption, not (forall zs. A ==> C) being exists zs. A && not C, where the negation of each conclusion
      // exists ws. P is the sequent ws. P without conclusions
      case (Nil, phi :: neg) =>
        val (avoid_, Goal(zs, props, negated)) = from(avoid, Nil, Nil, Nil, List(phi), Nil): @unchecked
        val concl = Concl(zs, props ++ negated.map(concl => Goal(concl.bound, concl.props, Nil)))
        from(avoid_, bound, assms, concls :+ concl, Nil, neg)

  // the normal form of a sequent by the laws of units, associativity, and literals, bottom-up: true and false are
  // absorbed (Top, Bot); a nested sequent among the assumptions that is a conjunction, a single alternative without
  // variables and assumptions, is flattened into them, and an alternative that is a disjunction, a single sequent
  // without variables, into the conclusions; the sequent with a single literal as its assumption and no conclusion is
  // the negated literal; an alternative exists zs. P is the negation of the sequent zs. P without conclusions and is
  // flattened as that; the first, cheap step of the simplifier, also after its other steps, idempotent; it moves
  // variables into enclosing prefixes and relies on the bound variables of a sequent being distinct (see from)
  def flatten(goal: Goal): Goal =
    flatten(goal.bound, Nil, Nil, goal.assms, goal.concls)

  // the assumptions `todo` and the alternatives `alternatives` added to the flattened sequent so far
  def flatten(
      bound: List[Var],
      assms: List[Prop],
      concls: List[Concl],
      todo: List[Prop],
      alternatives: List[Concl]
  ): Goal =
    (todo, alternatives) match
      case (Nil, Nil) =>
        if assms.contains(Bot) || concls.exists(_.props.isEmpty) then Top
        else if assms.isEmpty && concls.isEmpty then Bot
        else Goal(bound, assms, concls)

      case ((atom: Atom) :: todo, alternatives) =>
        flatten(bound, assms :+ atom, concls, todo, alternatives)

      case ((goal: Goal) :: todo, alternatives) =>
        flatten(goal) match
          case Top =>
            flatten(bound, assms, concls, todo, alternatives)

          case Goal(Nil, Nil, List(Concl(zs, props))) =>
            flatten(bound ++ zs, assms ++ props, concls, todo, alternatives)

          case Goal(Nil, List(Atom(Not(phi))), Nil) =>
            flatten(bound, assms :+ Atom(phi), concls, todo, alternatives)

          case Goal(Nil, List(Atom(phi)), Nil) =>
            flatten(bound, assms :+ Atom(Not(phi)), concls, todo, alternatives)

          case goal_ =>
            flatten(bound, assms :+ goal_, concls, todo, alternatives)

      case (Nil, Concl(zs, props) :: alternatives) =>
        flatten(Goal(zs, props, Nil)) match
          // the alternative was false
          case Top =>
            flatten(bound, assms, concls, Nil, alternatives)

          // the alternative is true
          case Bot =>
            flatten(bound, assms, concls :+ Concl(Nil, Nil), Nil, alternatives)

          case Goal(Nil, List(goal: Goal), Nil) =>
            flatten(bound ++ goal.bound, assms ++ goal.assms, concls ++ goal.concls, Nil, alternatives)

          case Goal(zs_, props_, _) =>
            flatten(bound, assms, concls :+ Concl(zs_, props_), Nil, alternatives)
