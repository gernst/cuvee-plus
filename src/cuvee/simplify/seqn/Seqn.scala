package cuvee.simplify.seqn

import cuvee.core._
import cuvee.simplify.Clause

// a sequent in refutation form: the facts contradict each other, for all xs, i.e. the clause
// forall xs. not (f₁ && ... && fₙ); a goal forall xs. A ==> C is the sequent of A and not C, the assertions at a
// check-sat are the sequent of the assertions; the bound variables of a sequent are distinct from all variables in
// its scope, which building ensures (see Seqn.facts) and steps that introduce binders must keep; `learned` is what
// its last simplification learned (see Learned), which equality ignores, so that rounds compare the facts only
case class Seqn(xs: List[Var], facts: List[Fact])(val learned: Option[Learned]):
  // the sequent as a formula, readable: forall xs. antecedents ==> conclusions, where the facts marked as conclusions
  // are negated again (see Fact), and if there is none, the last literal among the facts, so that a clause reads as an
  // implication where it can
  def formula: Expr =
    if closed then True
    else if facts.isEmpty then False
    else implication

  def implication: Expr =
    val ant =
      for case fact <- facts if !fact.concl
      yield fact.assumption
    val suc =
      for case fact <- facts if fact.concl
      yield fact.conclusion
    val last = facts.lastIndexWhere(_.isInstanceOf[Fact.Literal])
    if suc.isEmpty && last >= 0
    then
      val others =
        for case (fact, index) <- facts.zipWithIndex if index != last
        yield fact.assumption
      Clause(xs, others, List(facts(last).conclusion))
    else Clause(xs, ant, suc)

  // the sequent with a substitution applied, its bound variables renamed where they would capture a free variable of
  // the range (see Subst.avoid)
  def subst(su: Subst[Type, Expr]): Seqn =
    val (rename, that) = su.avoid(xs)
    val facts_ =
      for fact <- facts
      yield fact.subst(that)
    Seqn(rename.lhs(xs), facts_)(None)

  // the literals among the facts, also those of nested sequents
  def literals: List[Expr] =
    for
      fact <- facts
      phi <- fact match
        case Fact.Literal(phi, _) => List(phi)
        case Fact.Node(seqn, _)   => seqn.literals
    yield phi

  // whether a fact is false, so that the sequent holds
  def closed: Boolean =
    facts.contains(Fact.Literal(False, false)) || facts.contains(Fact.Literal(False, true))

// a fact of a sequent: a literal, never true, false only to close the sequent, or a nested sequent, which as a fact
// is the clause forall ys. not (g₁ && ... && gₘ); `concl` marks a fact that came from a conclusion, which the printer
// puts back as the conclusion, negated; it has no meaning for the logic
enum Fact:
  case Literal(phi: Expr, concl: Boolean)
  case Node(seqn: Seqn, concl: Boolean)

  def concl: Boolean

  def subst(su: Subst[Type, Expr]): Fact =
    this match
      case Literal(phi, concl) => Literal(su(phi), concl)
      case Node(seqn, concl)   => Node(seqn.subst(su), concl)

  // the fact as an assumption
  def assumption: Expr =
    this match
      case Literal(phi, _) => phi
      case Node(seqn, _)   => seqn.formula

  // the negation of the fact as a conclusion: of a literal its negation in normal form (see Simplify.not), of a nested
  // sequent forall ys. not (gs) the existential exists ys. gs
  def conclusion: Expr =
    this match
      case Literal(phi, _) =>
        cuvee.simplify.Simplify.not(phi)

      case Node(Seqn(ys, gs), _) =>
        val body = And(gs.map(_.assumption))
        if ys.isEmpty then body else Ex(ys, body)

object Seqn:
  // the sequent of a goal: its negation is the fact, a conclusion
  def goal(phi: Expr): Seqn =
    val (xs, facts) = Seqn.facts(phi.free, Not(phi), true)
    normalize(xs, facts)

  // the sequent of facts that contradict each other, e.g. the assertions at a check-sat, whose free variables, e.g.
  // the bound variables of a let at the top, are bound by the sequent
  def refutation(phis: List[Expr]): Seqn =
    val (xs, facts) = Seqn.facts(phis.flatMap(_.free).toSet, phis, false)
    normalize(xs, facts)

  // the facts of formulas, from left to right, each in the scope of the variables bound before
  def facts(scope: Set[Var], phis: List[Expr], concl: Boolean): (List[Var], List[Fact]) =
    phis match
      case Nil =>
        (Nil, Nil)

      case phi :: rest =>
        val (xs, facts) = Seqn.facts(scope, phi, concl)
        val (ys, facts_) = Seqn.facts(scope ++ xs, rest, concl)
        (xs ++ ys, facts ++ facts_)

  // the facts of a formula that holds, the variables that it binds in the prefix of the sequent first, renamed apart
  // from `scope`: negations move inwards, conjunctions are several facts, existential quantifiers and let bind in the
  // prefix, disjunctions, implications, and universal quantifiers are nested sequents of the negated parts, other
  // formulas are literals; the parts of an implication before the arrow are no conclusions, those after it keep
  // `concl`
  def facts(scope: Set[Var], phi: Expr, concl: Boolean): (List[Var], List[Fact]) =
    phi match
      case True        => (Nil, Nil)
      case Not(False)  => (Nil, Nil)
      case Not(Not(p)) => facts(scope, p, concl)

      case And(phis)      => facts(scope, phis, concl)
      case Not(Or(phis))  => facts(scope, phis.map(Not(_)), concl)
      case Not(Imp(p, q)) => refuted(scope, p, q, concl)

      case Ex(ys, body) =>
        val (ys_, re) = Subst.rename(ys, scope)
        val (zs, facts) = Seqn.facts(scope ++ ys_, re(body), concl)
        (ys_ ++ zs, facts)

      case Not(All(ys, body)) =>
        facts(scope, Ex(ys, Not(body)), concl)

      case Let(ys, args, body) =>
        val (ys_, re) = Subst.rename(ys, scope ++ args.flatMap(_.free))
        val definitions =
          for (y, arg) <- ys_.zip(args)
          yield Eq(y, arg)
        val (zs, facts) = Seqn.facts(scope ++ ys_, definitions :+ re(body), concl)
        (ys_ ++ zs, facts)

      case Not(Let(ys, args, body)) =>
        facts(scope, Let(ys, args, Not(body)), concl)

      case Or(phis) =>
        node(scope, phis.map(Not(_)), Nil, true, concl)

      case Imp(p, q) =>
        node(scope, List(p), List(Not(q)), true, concl)

      case Not(And(phis)) =>
        node(scope, phis, Nil, false, concl)

      case All(ys, body) =>
        val (ys_, re) = Subst.rename(ys, scope)
        nested(scope ++ ys_, ys_, Seqn.facts(scope ++ ys_, Not(re(body)), true), concl)

      case Not(Ex(ys, body)) =>
        val (ys_, re) = Subst.rename(ys, scope)
        nested(scope ++ ys_, ys_, Seqn.facts(scope ++ ys_, re(body), false), concl)

      case Not(atom) =>
        (Nil, List(Fact.Literal(cuvee.simplify.Simplify.not(atom), concl)))

      case _ =>
        (Nil, List(Fact.Literal(phi, concl)))

  // the facts of a refuted implication p ==> q: p, which is no conclusion, and not q, which keeps `concl`
  def refuted(scope: Set[Var], p: Expr, q: Expr, concl: Boolean): (List[Var], List[Fact]) =
    val (xs, ps) = Seqn.facts(scope, p, false)
    val (ys, qs) = Seqn.facts(scope ++ xs, Not(q), concl)
    (xs ++ ys, ps ++ qs)

  // the nested sequent of `before`, no conclusions, and `after`, conclusions if `marked`, a fact marked `concl`
  def node(scope: Set[Var], before: List[Expr], after: List[Expr], marked: Boolean, concl: Boolean): (List[Var], List[Fact]) =
    val (xs, facts) = Seqn.facts(scope, before, false)
    val (ys, facts_) = Seqn.facts(scope ++ xs, after, marked)
    nested(scope ++ xs ++ ys, xs ++ ys, (Nil, facts ++ facts_), concl)

  // a nested sequent as facts by the laws of units and associativity: one containing false holds and is no fact, one
  // without facts is false, one without variables of a single literal is the negated literal, and one without
  // variables of a single nested sequent is its facts, whose variables bind in the prefix of the enclosing sequent
  def nested(scope: Set[Var], xs: List[Var], inner: (List[Var], List[Fact]), concl: Boolean): (List[Var], List[Fact]) =
    val (ys, facts) = inner
    val seqn = normalize(xs ++ ys, facts)
    seqn match
      case _ if seqn.closed =>
        (Nil, Nil)

      case Seqn(_, Nil) =>
        (Nil, List(Fact.Literal(False, concl)))

      case Seqn(Nil, List(Fact.Literal(phi, _))) =>
        (Nil, List(Fact.Literal(cuvee.simplify.Simplify.not(phi), concl)))

      case Seqn(Nil, List(Fact.Node(Seqn(zs, gs), _))) =>
        (zs, gs)

      case _ =>
        (Nil, List(Fact.Node(seqn, concl)))

  // the sequent with those of its variables x eliminated that a literal x == t among its facts defines, where t does
  // not mention x: if t is small, so that the sequent stays as readable, or if x occurs at most once elsewhere, so
  // that it does not grow (see Clause.eliminate); a definition by a larger term stays, which the context uses as an
  // equation; none if there is no such definition
  def define(seqn: Seqn): Option[Seqn] =
    val Seqn(xs, facts) = seqn
    val counts = Clause.occurrences(facts.map(_.assumption))
    val definitions =
      for
        case fact @ Fact.Literal(eq, _) <- facts.iterator
        (x, t) <- Clause.definition(xs, eq)
        if Clause.small(t) || counts.getOrElse(x, 0) <= 2
      yield (x, t, fact)

    definitions.nextOption() match
      case Some((x, t, definition)) =>
        val su = Subst.from(List(x), List(t))
        val facts_ =
          for fact <- facts if fact != definition
          yield fact.subst(su)
        val seqn_ = normalize(xs.filter(_ != x), facts_)
        Some(define(seqn_).getOrElse(seqn_))

      case None =>
        unconstrained(seqn)

  // the sequent without a literal that constrains one of its variables x that no other fact mentions, which a choice
  // of x satisfies: x, not x, or x == t where t does not mention x; forall x. not (P(x) && R) is not R if x does not
  // occur in R and some x satisfies P, e.g. a variable of a let whose definition was used up; none if there is none
  def unconstrained(seqn: Seqn): Option[Seqn] =
    val Seqn(xs, facts) = seqn
    val dropped =
      for
        case fact @ Fact.Literal(phi, _) <- facts.iterator
        x <- constrained(xs, phi)
        if facts.forall(other => other == fact || !other.assumption.free.contains(x))
      yield fact
    dropped.nextOption() match
      case Some(fact) =>
        val seqn_ = normalize(xs, facts.filter(_ != fact))
        Some(define(seqn_).getOrElse(seqn_))

      case None =>
        None

  // the variable among `xs` that a literal constrains on its own, if some value of it satisfies the literal
  def constrained(xs: List[Var], phi: Expr): Option[Var] =
    phi match
      case x: Var if xs.contains(x)                                   => Some(x)
      case Not(x: Var) if xs.contains(x)                              => Some(x)
      case Eq(x: Var, t) if xs.contains(x) && !t.free.contains(x)     => Some(x)
      case Eq(t, x: Var) if xs.contains(x) && !t.free.contains(x)     => Some(x)
      case _                                                          => None

  // a sequent whose facts contain false is closed, its other facts dropped; the variables that its facts do not mention
  // are dropped
  def normalize(xs: List[Var], facts: List[Fact]): Seqn =
    val closed =
      facts.find:
        case Fact.Literal(False, _) => true
        case _                      => false
    closed match
      case Some(fact) =>
        Seqn(Nil, List(fact))(None)

      case None =>
        val free = facts.flatMap(_.assumption.free).toSet
        Seqn(xs.filter(free.contains), facts)(None)

// what the last simplification of a sequent learned, so that the next one does not repeat it: the context it was
// simplified in, that context with the variables of the sequent bound, and the parts of its facts
case class Learned(base: Context, bound: Context, parts: Part)

// the facts of a sequent arranged by halves (see Simplifier.part), with what their last simplification learned
enum Part:
  // a fact, and the context and depth in which it simplified to itself, if it did
  case Leaf(fact: Fact, stable: Option[(Context, Int)])
  // two parts and the contexts in which they were simplified (see Halves)
  case Pair(left: Part, right: Part, halves: Option[Halves])
  case Empty

  def facts: List[Fact] =
    this match
      case Leaf(fact, _)        => List(fact)
      case Pair(left, right, _) => left.facts ++ right.facts
      case Empty                => Nil

object Part:
  // the facts by halves, nothing learned
  def of(facts: List[Fact]): Part =
    facts match
      case Nil =>
        Part.Empty

      case List(fact) =>
        Part.Leaf(fact, None)

      case _ =>
        val (left, right) = facts.splitAt(facts.length / 2)
        Part.Pair(of(left), of(right), None)

// the contexts of the halves of a pair of parts: the left one is `base` with the facts of the right part as they were
// (`right`), the right one is `base` with the variables `xs` that the left part bound and its facts simplified
// (`left`); each is reused while its base is the same object and its facts are equal
case class Halves(base: Context, right: List[Fact], leftContext: Context, xs: List[Var], left: List[Fact], rightContext: Context)
