package cuvee.simplify

import util.Name
import util.Rational
import util.disjoint

import cuvee.core._
import cuvee.core.Expr.given
import scala.math.Ordering.Implicits.infixOrderingOps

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
  // helper of its own, after the arguments are normalized (see term); negations and the forms of comparisons are taken
  // care of by flatten; the result is flattened again if it differs, so the rules must be a normal form, i.e. applying
  // them again changes nothing, and may give true, false, or a formula built by the connectives
  def literal(phi: Expr): Expr =
    phi match
      case _: Var | _: Lit =>
        phi

      case Eq(left, right) =>
        eq(term(left), term(right))

      case Eqv(left, right) =>
        eq(term(left), term(right))

      case Distinct(exprs) =>
        distinct(terms(exprs))

      case Ints.lt(left, right) =>
        Poly.lt(Ints.ring, poly(Ints.ring, term(left), term(right)))

      case Reals.lt(left, right) =>
        Poly.lt(Reals.ring, poly(Reals.ring, term(left), term(right)))

      case Ints.le(left, right) =>
        Poly.le(Ints.ring, poly(Ints.ring, term(left), term(right)))

      case Reals.le(left, right) =>
        Poly.le(Reals.ring, poly(Reals.ring, term(left), term(right)))

      case App(fun, inst, typ, args) if phi.isArith =>
        arith(fun, inst, typ, terms(args))

      case Ints.div(left, right) =>
        div(term(left), term(right))

      case Ints.mod(left, right) =>
        mod(term(left), term(right))

      case Ite(test, left, right) =>
        ite(term(test), term(left), term(right))

      case Select(base, index) =>
        select(term(base), term(index))

      case Store(base, index, value) =>
        store(term(base), term(index), term(value))

      case Is(expr, fun) =>
        is(term(expr), fun)

      case As(expr, typ) =>
        as(term(expr), typ)

      case Diff(xs, expr) =>
        diff(xs, term(expr))

      case Old(expr) =>
        old(term(expr))

      case Prop(op, args) =>
        prop(op, terms(args))

      case Eps(updates) =>
        eps(phi.typ, upds(updates))

      case Lam(bound, body, typ) =>
        lam(bound, term(body), typ)

      case Let(bound, args, body) =>
        let(bound, terms(args), term(body))

      case App(fun, inst, typ, args) =>
        app(fun, inst, typ, terms(args))

      // the combinators of trace equation systems, matches, and recursive functions, their parts normalized
      case _ =>
        phi.map(term)

  // an argument in normal form: a formula as a clause (see normalize), also an atom, so that e.g. the test of ite is
  // in the same form as the formulas around, other terms by the rules of their kind (see literal)
  def term(expr: Expr): Expr =
    if expr.typ == Sort.bool
    then normalize(expr)
    else literal(expr)

  def terms(exprs: List[Expr]): List[Expr] =
    exprs.map(term)

  // a case of a choice, its guard and its result normalized
  def upd(upd: Upd): Upd =
    Upd(term(upd.cond), term(upd.rhs))

  def upds(upds: List[Upd]): List[Upd] =
    upds.map(upd)

  // the negation of a formula in normal form, e.g. of the equation with false, also of a fact in the context: of a
  // comparison the comparison of the other direction, e.g. b <= a of a < b, since comparisons are never negated; it is
  // in normal form, too: the sides keep their positive summands, and on Int the constant that < leaves on the left and
  // <= on the right stays there (see Poly.lt, Poly.le)
  def not(phi: Expr): Expr =
    phi match
      case True                  => False
      case False                 => True
      case Not(psi)              => psi
      case Ints.lt(left, right)  => Ints.le(right, left)
      case Reals.lt(left, right) => Reals.le(right, left)
      case Ints.le(left, right)  => Ints.lt(right, left)
      case Reals.le(left, right) => Reals.lt(right, left)
      case _                     => Not(phi)

  // the difference right - left of the sides of a comparison as a normalized polynomial, the comparison is 0 < it or
  // 0 <= it in normal form (see Poly.lt, Poly.le)
  def poly(ring: Ring, left: Expr, right: Expr): Poly =
    Poly.normalize(Poly.minus(Poly.from(ring, right), Poly.from(ring, left)))

  // a sum, difference, negation, or product in normal form, the term of its normalized polynomial, from which
  // Poly.read reads it back without normalizing
  def arith(fun: Fun, inst: List[Type], typ: Type, args: List[Expr]): Expr =
    val ring = Ring(typ).get
    Poly(ring, Poly.normalize(Poly.from(ring, App(fun, inst, typ, args))))

  // equal terms, literals, and the truth values are decided; an equation with true is the other side, one with false
  // its negation; a conditional is lifted over the equation, e.g. ite(c, 1, 0) == 0 is ite(c, false, true), which is
  // !c; lambdas are equal if their bodies are for all values of their variables, which are renamed apart; equations
  // on Int and Real that remain are those of polynomials (see Poly.eq)
  def eq(left: Expr, right: Expr): Expr =
    (left, right) match
      case _ if left == right =>
        True

      case (Lit(a, _), Lit(b, _)) =>
        if a == b then True else False

      case (_, True)  => left
      case (True, _)  => right
      case (_, False) => not(left)
      case (False, _) => not(right)

      case (Ite(test, a, b), d) =>
        ite(test, eq(a, d), eq(b, d))

      case (d, Ite(test, a, b)) =>
        ite(test, eq(d, a), eq(d, b))

      case (Lam(xs, body, _), Lam(ys, body_, _)) if xs.length == ys.length =>
        val (zs, re) = Subst.rename(xs, (body.free -- xs) ++ (body_.free -- ys))
        All(zs, eq(re(body), Subst.from(ys, zs)(body_)))

      case _ =>
        Ring(left.typ) match
          case Some(ring) =>
            orient(Poly.eq(ring, poly(ring, left, right)))

          case None =>
            orient(Eq(left, right))

  // an equation with its sides in the order of terms, the same for all sorts, so that a = b and b = a are one
  def orient(phi: Expr): Expr =
    phi match
      case Eq(left, right) if right < left =>
        Eq(right, left)

      case _ =>
        phi

  // false if two of the expressions are equal, true if all of them are pairwise different, e.g. literals, two
  // expressions are distinct exactly if they are not equal
  def distinct(exprs: List[Expr]): Expr =
    val eqs = for case a :: rest <- exprs.tails.toList; b <- rest yield eq(a, b)

    if eqs contains True
    then False
    else if eqs forall (_ == False)
    then True
    else
      exprs match
        case List(a, b) => not(orient(Eq(a, b)))
        case _          => Distinct(exprs)

  // SMT-LIB semantics: for n != 0, m = n * (m div n) + (m mod n) with 0 <= m mod n < |n|, division by zero is
  // unspecified and therefore left alone
  def div(left: Expr, right: Expr): Expr =
    (left, right) match
      case (Lit(m: BigInt, _), Lit(n: BigInt, _)) if n != 0 =>
        val r = m mod n.abs
        Lit((m - r) / n, Sort.int)

      case (_, Lit(n: BigInt, _)) if n == 1 =>
        left

      case (_, Lit(n: BigInt, _)) if n == -1 =>
        Ints.uminus(left)

      case _ =>
        Ints.div(left, right)

  def mod(left: Expr, right: Expr): Expr =
    (left, right) match
      case (Lit(m: BigInt, _), Lit(n: BigInt, _)) if n != 0 =>
        Lit(m mod n.abs, Sort.int)

      case (_, Lit(n: BigInt, _)) if n == 1 || n == -1 =>
        Ints.zero

      case _ =>
        Ints.mod(left, right)

  def ite(test: Expr, left: Expr, right: Expr): Expr =
    (test, left, right) match
      case (True, _, _)       => left
      case (False, _, _)      => right
      case _ if left == right => left
      case (_, True, False)   => test
      case (_, False, True)   => not(test)
      case _                  => Ite(test, left, right)

  // read over write, and beta reduction of lambdas
  def select(base: Expr, index: Expr): Expr =
    base match
      case Store(_, `index`, value) =>
        value

      case Lam(List(x), body, _) =>
        Subst.from(List(x), List(index))(body)

      case Store(base_, index_, _) if eq(index_, index) == False =>
        Select(base_, index)

      case _ =>
        Select(base, index)

  def store(base: Expr, index: Expr, value: Expr): Expr =
    (base, value) match
      // overwritten
      case (Store(base_, `index`, _), _) =>
        Store(base_, index, value)

      // writes back what is already stored
      case (_, Select(`base`, `index`)) =>
        base

      case _ =>
        Store(base, index, value)

  // the tester of the constructor `fun` holds for an application of `fun` itself; that it fails for an application of
  // another constructor needs to know that the other function is one, i.e. the datatypes
  def is(expr: Expr, fun: Fun): Expr =
    expr match
      case App(`fun`, _, _, _) => True
      case _                   => Is(expr, fun)

  // nested annotations of the type are one, the inner one states the same type after type checking
  def as(expr: Expr, typ: Type): Expr =
    expr match
      case As(expr_, _) => As(expr_, typ)
      case _            => As(expr, typ)

  // derivatives are computed by Derivative, which is no normalization
  def diff(xs: List[Var], expr: Expr): Expr =
    Diff(xs, expr)

  // the value at the entry of the procedure differs only in the values of the variables
  def old(expr: Expr): Expr =
    if expr.free.isEmpty
    then expr
    else Old(expr)

  def prop(op: Name, args: List[Expr]): Expr =
    Prop(op, args)

  // a choice, the update of a trace: nested choices are flattened, cases with equal results are merged by the
  // disjunction of their guards, and a single case is its result; without cases, the result of type `typ` is not
  // specified; only cases with equal results are merged (ideas/database.md, "Conditional stores")
  def eps(typ: Type, updates: List[Upd]): Expr =
    val merged = Eps.flatten(updates).foldLeft(List.empty[Upd])(merge)

    merged match
      case Nil               => Unspecified(typ)
      case List(Upd(_, rhs)) => rhs
      case _                 => Eps(merged)

  // the cases `merged` with the case `upd` added: a case with an equal result takes the disjunction of both guards,
  // normalized right away
  def merge(merged: List[Upd], upd: Upd): List[Upd] =
    merged.indexWhere(other => eq(other.rhs, upd.rhs) == True) match
      case -1 =>
        merged :+ upd

      case i =>
        val Upd(cond, rhs) = merged(i)
        merged.updated(i, Upd(normalize(Or(List(cond, upd.cond))), rhs))

  // eta reduction: the lambda of array type that selects the elements of an array is that array, but not one of
  // function type; and the lambda that applies a function value to its variables is that function value
  def lam(bound: List[Var], body: Expr, typ: Type): Expr =
    (bound, body, typ) match
      case (List(x), Select(base, index), Sort(Con.array, _)) if index == x && !base.free.contains(x) =>
        base

      case (_, Apply(f, args), _) if args == bound && (bound disjoint f.free) =>
        f

      case _ =>
        Lam(bound, body, typ)

  // unused bindings are dropped
  def let(bound: List[Var], args: List[Expr], body: Expr): Expr =
    val pairs = (bound zip args).filter((x, _) => body.free contains x)
    if pairs.isEmpty
    then body
    else Let(pairs.map(_._1), pairs.map(_._2), body)

  // beta reduction of applications of function values; selectors of constructor applications need the datatypes,
  // which the normal form does not know
  def app(fun: Fun, inst: List[Type], typ: Type, args: List[Expr]): Expr =
    App(fun, inst, typ, args) match
      case Apply(Lam(bound, body, _), args_) =>
        Subst.from(bound, args_)(body)

      case expr =>
        expr
