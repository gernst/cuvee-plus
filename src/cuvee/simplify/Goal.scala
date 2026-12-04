package cuvee.simplify

import cuvee.core._

// the sequent forall bound. atoms, pending, goals ==> lits || concls in normal form: the assumptions are literals and
// nested sequents, the conclusions a disjunction of literals and of alternatives (see Concl), none for false; the
// literals among the assumptions are split by the forward pass, triggers are tried at the terms of those `pending` and
// not again at `atoms`; literals are never true or false (see Top and Bot)
case class Goal(
    bound: List[Var],
    atoms: List[Expr],
    pending: List[Expr],
    goals: List[Goal],
    lits: List[Expr],
    concls: List[Concl]
)

// an alternative among the conclusions of a sequent, exists bound. atoms && goals; once flattened, with at least two
// conjuncts or bound variables, since a single literal is among the literals of the conclusions and a single sequent
// is merged into them; no triggers are tried under the existential quantifier, hence one list of literals
case class Concl(bound: List[Var], atoms: List[Expr], goals: List[Goal])

// false, the sequent without conclusions; the trivial sequents are normalized into Top and Bot (see Goal.flatten), so
// that true and false are never literals
object Bot extends Goal(Nil, Nil, Nil, Nil, Nil, Nil)

// true, the sequent whose single alternative is the empty conjunction
object Top extends Goal(Nil, Nil, Nil, Nil, Nil, List(Concl(Nil, Nil, Nil)))

object Goal:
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

  // the negation of a literal, a literal again
  def not(phi: Expr): Expr =
    phi match
      case Not(psi) => psi
      case _        => Not(phi)

  // the negation of a sequent as an alternative, not (forall zs. A ==> L || C) being exists zs. A && not L && not C
  def not(goal: Goal): Concl =
    Concl(goal.bound, goal.atoms ++ goal.pending ++ goal.lits.map(not), goal.goals ++ goal.concls.map(not))

  // the negation of an alternative exists zs. P as the sequent zs. P without conclusions, its literals pending
  def not(concl: Concl): Goal =
    Goal(concl.bound, Nil, concl.atoms, concl.goals, Nil, Nil)

  // a formula as a sequent, renamed apart from its free variables, not yet flattened (see flatten, the first step of
  // the simplifier)
  def from(phi: Expr): Goal =
    val (_, goal) = from(phi.free, Nil, Nil, Nil, Nil, Nil, Nil, List(phi))
    goal

  // the variables in scope `avoid` extended by all variables bound in the sequent, and the sequent with the formulas
  // `pos` added to its assumptions and the formulas `neg` to its conclusions so far; its bound variables are renamed
  // apart from those in scope, so that they are distinct (see flatten); the literals among the assumptions are pending,
  // since no trigger has been tried at them; negations move a formula to the other side, except those of atoms, which
  // are literals where they occur; existential quantifiers among the assumptions and universal ones among the
  // conclusions bind in the prefix; let binds its variables by equations; the other formulas are nested sequents among
  // the assumptions and alternatives among the conclusions; nothing is cancelled out here
  def from(
      avoid: Set[Var],
      bound: List[Var],
      pending: List[Expr],
      goals: List[Goal],
      lits: List[Expr],
      concls: List[Concl],
      pos: List[Expr],
      neg: List[Expr]
  ): (Set[Var], Goal) =
    (pos, neg) match
      case (Nil, Nil) =>
        (avoid, Goal(bound, Nil, pending, goals, lits, concls))

      // the assumptions

      case (True :: pos, neg) =>
        from(avoid, bound, pending, goals, lits, concls, pos, neg)

      case (False :: _, _) =>
        (avoid, Top)

      // a negated atom stays a literal among the assumptions (see below)
      case (Not(phi) :: pos, neg) if !atomic(phi) =>
        from(avoid, bound, pending, goals, lits, concls, pos, phi :: neg)

      case (And(phis) :: pos, neg) =>
        from(avoid, bound, pending, goals, lits, concls, phis ++ pos, neg)

      case (Ex(xs, body) :: pos, neg) =>
        val (xs_, re) = Subst.rename(xs, avoid)
        from(avoid ++ xs_, bound ++ xs_, pending, goals, lits, concls, re(body) :: pos, neg)

      case (Let(xs, args, body) :: pos, neg) =>
        val (xs_, re) = Subst.rename(xs, avoid ++ args.free)
        from(avoid, bound, pending, goals, lits, concls, Ex(xs_, And(Eq(xs_, args) :+ re(body))) :: pos, neg)

      case (phi :: pos, neg) if literal(phi) =>
        from(avoid, bound, pending :+ phi, goals, lits, concls, pos, neg)

      // a disjunction, an implication, or a universal quantifier: the sequent with the formula as its conclusion
      case (phi :: pos, neg) =>
        val (avoid_, goal) = from(avoid, Nil, Nil, Nil, Nil, Nil, Nil, List(phi))
        from(avoid_, bound, pending, goals :+ goal, lits, concls, pos, neg)

      // the conclusions

      case (Nil, False :: neg) =>
        from(avoid, bound, pending, goals, lits, concls, Nil, neg)

      case (Nil, True :: _) =>
        (avoid, Top)

      // a negated atom stays a literal among the conclusions (see below)
      case (Nil, Not(phi) :: neg) if !atomic(phi) =>
        from(avoid, bound, pending, goals, lits, concls, List(phi), neg)

      case (Nil, Or(phis) :: neg) =>
        from(avoid, bound, pending, goals, lits, concls, Nil, phis ++ neg)

      case (Nil, Imp(left, right) :: neg) =>
        from(avoid, bound, pending, goals, lits, concls, List(left), right :: neg)

      case (Nil, All(xs, body) :: neg) =>
        val (xs_, re) = Subst.rename(xs, avoid)
        from(avoid ++ xs_, bound ++ xs_, pending, goals, lits, concls, Nil, re(body) :: neg)

      case (Nil, Let(xs, args, body) :: neg) =>
        val (xs_, re) = Subst.rename(xs, avoid ++ args.free)
        from(avoid, bound, pending, goals, lits, concls, Nil, All(xs_, Imp(And(Eq(xs_, args)), re(body))) :: neg)

      case (Nil, phi :: neg) if literal(phi) =>
        from(avoid, bound, pending, goals, lits :+ phi, concls, Nil, neg)

      // a conjunction or an existential quantifier: the alternative is the negation of the sequent with the formula as
      // its assumption (see not)
      case (Nil, phi :: neg) =>
        val (avoid_, goal) = from(avoid, Nil, Nil, Nil, Nil, Nil, List(phi), Nil)
        from(avoid_, bound, pending, goals, lits, concls :+ not(goal), Nil, neg)

  // the normal form of a sequent by the laws of units, associativity, and literals, bottom-up: true and false are
  // absorbed (Top, Bot); a nested sequent among the assumptions that is a conjunction, a single alternative or literal
  // without variables and assumptions, is flattened into them, and an alternative that is a disjunction, a single
  // sequent without variables, into the conclusions; the sequent with a single literal as its assumption and no
  // conclusion is the negated literal; an alternative exists zs. P is the negation of the sequent zs. P without
  // conclusions and is flattened as that; the first, cheap step of the simplifier, also after its other steps,
  // idempotent; literals moved into a sequent are pending there; it moves variables into enclosing prefixes and relies
  // on the bound variables of a sequent being distinct (see from)
  def flatten(goal: Goal): Goal =
    flatten(goal.bound, goal.atoms, goal.pending, Nil, goal.lits, Nil, goal.goals, goal.concls)

  // the nested sequents `todo` and the alternatives `alternatives` added to the flattened sequent so far
  def flatten(
      bound: List[Var],
      atoms: List[Expr],
      pending: List[Expr],
      goals: List[Goal],
      lits: List[Expr],
      concls: List[Concl],
      todo: List[Goal],
      alternatives: List[Concl]
  ): Goal =
    (todo, alternatives) match
      case (Nil, Nil) =>
        if goals.contains(Bot) || concls.exists(concl => concl.atoms.isEmpty && concl.goals.isEmpty) then Top
        else if atoms.isEmpty && pending.isEmpty && goals.isEmpty && lits.isEmpty && concls.isEmpty then Bot
        else Goal(bound, atoms, pending, goals, lits, concls)

      case (goal :: todo, alternatives) =>
        flatten(goal) match
          case Top =>
            flatten(bound, atoms, pending, goals, lits, concls, todo, alternatives)

          case Goal(Nil, Nil, Nil, Nil, Nil, List(Concl(zs, atoms_, goals_))) =>
            flatten(bound ++ zs, atoms, pending ++ atoms_, goals ++ goals_, lits, concls, todo, alternatives)

          case Goal(Nil, Nil, Nil, Nil, List(phi), Nil) =>
            flatten(bound, atoms, pending :+ phi, goals, lits, concls, todo, alternatives)

          case Goal(Nil, List(phi), Nil, Nil, Nil, Nil) =>
            flatten(bound, atoms, pending :+ not(phi), goals, lits, concls, todo, alternatives)

          case Goal(Nil, Nil, List(phi), Nil, Nil, Nil) =>
            flatten(bound, atoms, pending :+ not(phi), goals, lits, concls, todo, alternatives)

          case goal_ =>
            flatten(bound, atoms, pending, goals :+ goal_, lits, concls, todo, alternatives)

      // the negation is built with its literals pending, hence its atoms are empty
      case (Nil, concl :: alternatives) =>
        flatten(not(concl)) match
          // the alternative was false
          case Top =>
            flatten(bound, atoms, pending, goals, lits, concls, Nil, alternatives)

          // the alternative is true
          case Bot =>
            flatten(bound, atoms, pending, goals, lits, concls :+ Concl(Nil, Nil, Nil), Nil, alternatives)

          case Goal(Nil, Nil, Nil, List(goal), Nil, Nil) =>
            flatten(
              bound ++ goal.bound,
              atoms ++ goal.atoms,
              pending ++ goal.pending,
              goals ++ goal.goals,
              lits ++ goal.lits,
              concls ++ goal.concls,
              Nil,
              alternatives
            )

          // the flattened negation has no conclusions unless it is Top (above)
          case Goal(Nil, Nil, List(phi), Nil, Nil, Nil) =>
            flatten(bound, atoms, pending, goals, lits :+ not(phi), concls, Nil, alternatives)

          case Goal(zs_, Nil, pending_, goals_, Nil, Nil) =>
            flatten(bound, atoms, pending, goals, lits, concls :+ Concl(zs_, pending_, goals_), Nil, alternatives)
