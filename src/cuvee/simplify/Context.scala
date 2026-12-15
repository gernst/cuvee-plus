package cuvee.simplify

import util.Constraint
import util.Linear
import util.Rational
import util.Simplex
import cuvee.Debug
import cuvee.core._
import cuvee.core.Expr.given
import scala.math.Ordering.Implicits.seqOrdering

// the context of a position in a formula, the facts that hold there, formulas in normal form (see Simplify), grouped
// by their theory, in the order in which a clause lists them (see Clause.group): equations in classes, comparisons and
// equations of arithmetic as linear constraints in a simplex, other literals, and quantified formulas, e.g. nested
// clauses among the antecedents and negated alternatives among the succedents, both looked up as they are;
// `solutions` are the equations of arithmetic in solved form x = t by their variable or constant x, whose solution
// the simplifier substitutes for x inside arithmetic (see Simplify.solve); `conflict` records whether two facts
// outside the simplex contradict each other, checked as each fact is added, except a disequation of terms that a
// later merge puts into one class (see inconsistent); `scope` are the free variables of the facts, apart from which
// the variables of a binder are renamed before the context enters it, since it writes its terms there, too;
// `rules` are the rewrite rules of its quantified facts (see Rule.local); `instances` are those of its quantified
// equations and comparisons at the terms of the goal (see instantiate); `users` are the registered terms of the
// classes by their subterms, themselves included, so that closing after a merge visits only the terms that contain a
// root that it retired (see close)
case class Context(
    classes: Classes,
    linear: Simplex[List[Expr]],
    literals: Set[Expr],
    quantified: Set[Expr],
    solutions: Map[Expr, Expr],
    conflict: Boolean,
    scope: Set[Var],
    rules: Rules,
    instances: Instances,
    users: Map[Expr, Set[Expr]] = Map()
):
  // the context in which `phis` hold: their conjuncts are facts, except true, with the instances that they trigger
  // (see instantiate)
  def assume(phis: List[Expr]): Context =
    admit(phis.flatMap(And.flattenStrong), 0)

  def assume(phi: Expr): Context =
    assume(List(phi))

  // the context in which `phis` fail: the negations of their disjuncts are facts (see Simplify.not), except that of
  // false
  def deny(phis: List[Expr]): Context =
    assume(phis.flatMap(Or.flattenStrong).map(Simplify.not))

  def deny(phi: Expr): Context =
    deny(List(phi))

  // the context that knows the terms of `phis` without facts about them, e.g. those of a formula simplified in it, at
  // which its quantified facts are instantiated (see instantiate)
  def know(phis: List[Expr]): Context =
    instantiate(Context.terms(phis), Nil, 0)

  def know(phi: Expr): Context =
    know(List(phi))

  // facts of a generation, 0 for those of the formula, 1 for instances, all of them first, so that the instances that
  // they trigger find the others as premises; closed if they retired roots; a quantified fact gives a rewrite rule
  // (see Rule.local) or, if its literals are atoms, the forward rules of its instances, never both
  def admit(facts: List[Expr], generation: Int): Context =
    val ctx = facts.foldLeft(this)(_.add(_))
    val closed = ctx.close(ctx.classes.retired.take(ctx.classes.retired.length - classes.retired.length))
    val locals =
      for
        phi <- facts
        rule <- Rule.local(phi)
      yield rule
    val forwards =
      for
        phi <- facts
        if Rule.local(phi).isEmpty && Context.literals(phi)
        rule <- Forward.from(instances.patterns, phi)
      yield rule
    closed.copy(rules = closed.rules ++ locals).instantiate(Context.terms(facts), forwards, generation)

  // a quantified fact for lookup only, which gives neither rules nor instances, e.g. an axiom that is no rule
  def axiom(phi: Expr): Context =
    copy(quantified = quantified + phi)

  // a fact, whose free variables enter the scope (see Simplify.once)
  def add(phi: Expr): Context =
    copy(scope = scope ++ phi.free).include(phi)

  // the context closed again under the instances of its quantified facts, given the terms and rules that became known
  // in a generation: the rules at the new terms, and the new rules at all known terms, the other triggers of a rule
  // at the known terms, so that each instance is made once, when the last of its terms or its rule becomes known;
  // terms of the bound, 1, trigger no instances, so that only the terms of the goal do; facts that merge classes later
  // do not trigger the rules again, which the rounds of the simplifier make up for
  def instantiate(terms: List[App], rules: List[Forward], generation: Int): Context =
    if generation >= instances.bound
    then this
    else
      val terms_ =
        for
          term <- terms
          if !instances.known(term)
        yield term
      val instances_ = instances.register(terms_, generation).register(rules)
      val ctx = copy(instances = instances_)

      val byTerms =
        for
          term <- terms_
          rule <- instances_.rulesOf(term.fun)
          case (App(fun, _, _, _), position) <- rule.triggers.zipWithIndex
          if fun == term.fun
          candidates = instances_.candidates(rule.triggers).updated(position, List((term, generation)))
          found <- Forward.instances(ctx.classes, rule, candidates)
        yield found
      val byRules =
        for
          rule <- rules
          found <- Forward.instances(ctx.classes, rule, instances_.candidates(rule.triggers))
        yield found

      (byTerms ++ byRules).distinct.foldLeft(ctx): (ctx, pair) =>
        val (instance, generation_) = pair
        if generation_ > ctx.instances.bound || ctx.instances.made.contains(instance)
        then ctx
        else
          Debug.count("simplify instances")
          val made = ctx.instances.made + instance
          ctx.copy(instances = ctx.instances.copy(made = made)).derive(instance, generation_)

  // the facts of an instance, decided by the theories, since the context cannot simplify: its conjuncts, the
  // conclusion of an implication whose premises hold, the other side of an equivalence one side of which holds, the
  // alternative of a disjunction that the others leave, false if they leave none, the branch of a conditional whose
  // test is decided, negations moved inwards, written over the roots of the classes, unless they are implied; only
  // equations and comparisons are facts (ideas/simplify.md, "Plan: the cheap simplifier"); an instance that is not
  // decided is dropped, the next round of the simplifier tries again
  def derive(phi: Expr, generation: Int): Context =
    phi match
      case And(phis) =>
        phis.foldLeft(this)((ctx, psi) => ctx.derive(psi, generation))

      case Imp(ant, suc) =>
        if holds(ant) then derive(suc, generation) else pending(phi, generation)

      case Eqv(left, right) =>
        if holds(left) then derive(right, generation)
        else if holds(right) then derive(left, generation)
        else pending(phi, generation)

      case Eq(left, right) if left.typ == Sort.bool =>
        if holds(left) then derive(right, generation)
        else if holds(right) then derive(left, generation)
        else pending(phi, generation)

      case Or(phis) =>
        val open =
          for
            psi <- phis
            if !denied(literal(psi))
          yield psi
        open match
          case Nil       => admit(List(False), generation)
          case List(psi) => derive(psi, generation)
          case _         => pending(phi, generation)

      case Ite(test, left, right) =>
        if holds(test) then derive(left, generation)
        else if denied(literal(test)) then derive(right, generation)
        else pending(phi, generation)

      case Not(And(phis)) =>
        derive(Or(phis.map(Simplify.not)), generation)

      case Not(Or(phis)) =>
        derive(And(phis.map(Simplify.not)), generation)

      case Not(Imp(ant, suc)) =>
        derive(And(List(ant, Simplify.not(suc))), generation)

      case False =>
        admit(List(False), generation)

      case _ =>
        val phi_ = literal(phi)
        phi_ match
          case _ if implied(phi_)          => this
          case Eq(_, _) | Comparison(_)     => admit(List(phi_), generation)
          case _                           => this

  // an instance that is not decided yet is dropped
  def pending(phi: Expr, generation: Int): Context =
    this

  // whether the conjuncts of a formula are implied (see literal)
  def holds(phi: Expr): Boolean =
    And.flatten(phi).forall(psi => implied(literal(psi)))

  // a literal written over the roots of the classes, a negated comparison as the comparison of the other direction
  // (see Simplify.not), as the facts are
  def literal(phi: Expr): Expr =
    phi match
      case Not(atom) => Simplify.not(normalize(atom))
      case _         => normalize(phi)

  // a fact by its theory: an equation merges the classes of its sides, written over the roots of the classes (see
  // normalize), so that a chain of definitions is followed, e.g. x = 3 and y = x + 1 give y the root 4 (see close); two
  // different literals in one class contradict each other, as does a disequation of terms in one class; a literal
  // contradicts its negation and false
  def include(phi: Expr): Context =
    phi match
      case Eq(left, right) =>
        val left_ = normalize(left)
        val right_ = normalize(right)
        val ctx = merge(left_, right_)
        Ring(left.typ) match
          case Some(ring) =>
            val lower = Poly.constraint(ring, left, right, false)
            val upper = Poly.constraint(ring, right, left, false)
            // the simplex and the solutions of the merged context, which merge extends (see moved, linked)
            val solutions_ = ctx.solutions ++ Context.solution(left_, right_) ++ Context.solution(right_, left_)
            ctx.copy(linear = ctx.constrain(List(lower, upper)), solutions = solutions_)

          case None =>
            ctx

      case Comparison(con) =>
        copy(linear = constrain(List(con))).fixed(phi)

      case Not(Eq(left, right)) =>
        val conflict_ = conflict || classes.equal(left, right) || literals.contains(Eq(left, right))
        copy(literals = literals + phi, conflict = conflict_)

      // an atom is a member of the class of false, so that congruence decides it, e.g. P(a) and !P(b) clash once a == b
      case Not(atom) if Clause.isAtomic(atom) =>
        val conflict_ = conflict || literals.contains(atom)
        copy(literals = literals + phi, conflict = conflict_).merge(normalize(atom), False)

      // and of the class of true
      case _ if Clause.isAtomic(phi) =>
        val conflict_ = conflict || phi == False || literals.contains(Not(phi))
        val ctx = copy(literals = literals + phi, conflict = conflict_)
        if phi == True || phi == False then ctx else ctx.merge(normalize(phi), True)

      case _ =>
        copy(quantified = quantified + phi)

  // the equation of the linear part of a comparison if its bounds meet, e.g. i = 100000 by i <= 100000 and 99999 < i
  // on Int, or i = 2 * n by i <= 2 * n and 2 * n <= i, which the classes and the solutions then use
  def fixed(phi: Expr): Context =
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
              case eq @ Eq(_, _) => add(eq)
              case _             => this

          case _ =>
            this

      case _ =>
        this

  // the simplex with constraints added, and the facts of arithmetic on their atoms (see Context.bounds)
  def constrain(cons: List[Constraint[List[Expr]]]): Simplex[List[Expr]] =
    linear.add(cons.flatMap(Context.bounds) ++ cons)

  // whether the simplex implies a constraint, given the facts of arithmetic on its atoms
  def entails(con: Constraint[List[Expr]]): Boolean =
    linear.add(Context.bounds(con)).implied(con)

  // the root of the class of a term, as which the context writes it
  def canon(expr: Expr): Expr =
    classes.find(expr)

  // the solution of a variable or constant of arithmetic, unless it has a literal value, which is its root
  def solution(expr: Expr): Option[Expr] =
    canon(expr) match
      case Lit(_, _) => None
      case root      => solutions.get(root)

  // a term written over the roots of the classes bottom-up, arithmetic in normal form again where a root replaced a
  // part of it (see Simplify.arith)
  def normalize(expr: Expr): Expr =
    expr match
      case App(fun, inst, typ, args) if args.nonEmpty =>
        val args_ =
          for arg <- args
          yield normalize(arg)
        val expr_ = App(fun, inst, typ, args_)
        if args_ != args && expr_.isArith
        then canon(Simplify.arith(fun, inst, typ, args_))
        else canon(expr_)

      case _ =>
        canon(expr)

  // the classes of two terms merged, which contradicts the context if their roots are two different literals
  def merge(left: Expr, right: Expr): Context =
    val a = classes.find(left)
    val b = classes.find(right)
    val conflict_ = conflict || clash(a, b)
    val classes_ = classes.merge(left, right)
    val ctx = copy(classes = classes_, conflict = conflict_).use(left).use(right)
    val root = classes_.find(left)
    if a == b
    then ctx
    else
      val child = if root == a then b else a
      ctx.moved(child, root).linked(child, root)

  // the solution of a variable whose class a merge put below another root, moved to that root, unless it has one or
  // the factors of the solution are not less than it (see Context.solution), since solution looks up the root
  def moved(child: Expr, root: Expr): Context =
    (solutions.get(child), solutions.get(root)) match
      case (Some(t), None) =>
        Context.solution(root, t) match
          case Some(pair) =>
            Debug.count("simplify solution moved")
            copy(solutions = solutions + pair)
          case None =>
            this
      case _ =>
        this

  // the monomials of the simplex with a factor that a merge put below another root, linked to the monomials with that
  // root instead, so that the simplex follows the classes into products, e.g. x * y == x' * y once x == x', and
  // x * y == 3 * y once x == 3, by which products with a factor of fixed value become linear, as Z3 linearizes them;
  // only roots that are no polynomials, which would have to be multiplied out
  def linked(child: Expr, root: Expr): Context =
    Ring(child.typ) match
      case Some(ring) if !root.isArith =>
        val monos =
          for
            factors <- linear.atoms.keys.toList
            if factors.length > 1 && factors.contains(child)
          yield factors
        if monos.isEmpty
        then this
        else
          Debug.count("simplify monomials linked", monos.length)
          val cons =
            for
              factors <- monos
              k = factors.count(_ == child)
              rest = factors.filterNot(_ == child)
              eq <- root match
                case Lit(value, _) =>
                  val c = Poly.rational(value)
                  val coeff = (1 to k).foldLeft(Rational(1))((r, _) => r * c)
                  if rest.isEmpty
                  then List(Linear(-coeff, Map(factors -> Rational(1))))
                  else List(Linear(Rational(0), Map(factors -> Rational(1), rest -> -coeff)))
                case _ =>
                  val factors_ = (rest ++ List.fill(k)(root)).sorted
                  List(Linear(Rational(0), Map(factors -> Rational(1), factors_ -> Rational(-1))))
              con <- List(Constraint(eq, false), Constraint(-eq, false))
            yield con
          copy(linear = constrain(cons))

      case _ =>
        this

  // a registered term indexed by its subterms (see users)
  def use(expr: Expr): Context =
    if users.get(expr).exists(_.contains(expr))
    then this
    else
      val users_ =
        Simplify.subterms(expr).foldLeft(users): (users, sub) =>
          users + (sub -> (users.getOrElse(sub, Set()) + expr))
      copy(users = users_)

  // the registered terms that contain a root that merges retired, `fresh`, written over the roots again (see
  // normalize), each merged with what it becomes, until no term changes, so that the facts are followed transitively,
  // whatever their order, e.g. y = x + 1 and x = 3 give y the root 4; each merge reduces the number of classes, so
  // this terminates; the other registered terms are written over the roots already
  def close(fresh: List[Expr]): Context =
    val changed =
      for
        expr <- fresh.flatMap(users.getOrElse(_, Set())).distinct
        expr_ = normalize(expr)
        if !classes.equal(expr, expr_)
      yield (expr, expr_)

    if changed.isEmpty
    then this
    else
      val ctx = changed.foldLeft(this)((ctx, pair) => ctx.merge(pair._1, pair._2).share(pair._1, pair._2))
      ctx.close(ctx.classes.retired.take(ctx.classes.retired.length - classes.retired.length))

  // the equation of two terms of arithmetic that congruence merged, for the simplex, if one of them is a factor of its
  // atoms, as Z3's e-graph notifies the theories of a merge of their shared terms (new_eq_eh): otherwise a constraint
  // on a[i] does not reach a[j] once i == j merges them, if a[j] is the root; the constraints there are not rewritten
  def share(left: Expr, right: Expr): Context =
    Ring(left.typ) match
      case Some(ring) if linear.atoms.keys.exists(factors => factors.contains(left) || factors.contains(right)) =>
        Debug.count("simplify congruence for the simplex")
        val lower = Poly.constraint(ring, left, right, false)
        val upper = Poly.constraint(ring, right, left, false)
        copy(linear = constrain(List(lower, upper)))

      case _ =>
        this

  // whether two classes that are merged have different literals as their roots
  def clash(left: Expr, right: Expr): Boolean =
    (left, right) match
      case (Lit(_, _), Lit(_, _))       => left != right
      case (True, False) | (False, True) => true
      case _                            => false

  // the atoms that hold in the context, those among the literals and the members of the class of true, at which the
  // atoms of conditions with unbound variables match (see Simplify.conditions)
  def atoms: List[Expr] =
    val listed =
      for
        phi <- literals.toList
        if Clause.isAtomic(phi)
      yield phi
    (listed ++ classes.classOf(True).filter(_ != True)).distinct

  // whether `phi` holds in the context, also if the context is inconsistent: an equation of terms of one class, or of
  // arithmetic that the simplex implies in both directions, a comparison that the simplex implies, a disequation of
  // arithmetic that the simplex implies in one direction, another formula by lookup
  //
  // a literal is implied exactly if its negation makes the context inconsistent, so that a literal that contradicts the
  // context is decided (ideas/simplify.md, "Plan: the cheap simplifier"): first by the classes, where a literal, true,
  // and false are the roots of their classes, and by the simplex, then by refuting the negation (see refutes), except
  // for equations of arithmetic, where refuting adds nothing to the simplex but congruence: assuming a disequation
  // conflicts only with the classes, and assuming an equation is infeasible in the convex set of the constraints only if
  // the difference of its sides has one sign there, which the simplex entails; another formula, quantified or of the
  // connectives, by the lookup of an identical fact, e.g. a disjunction among the antecedents repeated as a goal
  def implied(phi: Expr): Boolean =
    inconsistent || {
      phi match
        case True =>
          true

        case False =>
          false

        case Eq(left, right) =>
          classes.equal(left, right) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, false))
                && entails(Poly.constraint(ring, right, left, false))

              case None =>
                refutes(Simplify.not(phi))
          }

        case Not(Eq(left, right)) =>
          literals.contains(phi) || {
            Ring(left.typ) match
              case Some(ring) =>
                entails(Poly.constraint(ring, left, right, true))
                || entails(Poly.constraint(ring, right, left, true))

              case None =>
                refutes(Eq(left, right))
          }

        case Comparison(con) =>
          entails(con) || strict(phi)

        case Not(atom) if Clause.isAtomic(atom) =>
          classes.equal(atom, False) || refutes(atom)

        case _ if Clause.isAtomic(phi) =>
          classes.equal(phi, True) || refutes(Not(phi))

        case _ =>
          quantified.contains(phi)
    }

  // whether a literal contradicts the context: the context with it as a fact, by the theories only, without rules or
  // instances, is inconsistent
  def refutes(phi: Expr): Boolean =
    Debug.count("simplify refutation")
    val ctx = add(phi)
    val closed = ctx.close(ctx.classes.retired.take(ctx.classes.retired.length - classes.retired.length))
    closed.inconsistent

  // a strict comparison a < b on Int by a <= b and the disequation of a and b among the literals, which the simplex does
  // not combine with the bounds, e.g. t < i by t <= i and t != i; the disequations written over the current roots,
  // since they keep the form they had when assumed
  def strict(phi: Expr): Boolean =
    phi match
      case Ints.lt(left, right) =>
        val difference = Poly.normalize(Poly.minus(Poly.from(Ints.ring, right), Poly.from(Ints.ring, left)))
        entails(Poly.constraint(Ints.ring, left, right, false)) && literals.exists:
          case Not(Eq(a, b)) if a.typ == Sort.int =>
            val other = Poly.normalize(Poly.minus(Poly.from(Ints.ring, normalize(b)), Poly.from(Ints.ring, normalize(a))))
            other == difference || Poly.normalize(Poly.negate(other)) == difference
          case _ =>
            false

      case _ =>
        false

  // the instances of the forward rules at the terms of an atom, in the context of its position, where the facts that
  // decide their conditions are known (ideas/simplify.md, "Plan: the cheap simplifier"): each instance made again,
  // also if it was made and dropped where the term occurred before, e.g. at the top of a round, before the antecedents
  // of the atom were facts
  def at(atom: Expr): Context =
    if instances.bound == 0 || instances.rules.isEmpty
    then this
    else
      val found =
        for
          term <- Context.terms(List(atom))
          rule <- instances.rulesOf(term.fun)
          case (App(fun, _, _, _), position) <- rule.triggers.zipWithIndex
          if fun == term.fun
          candidates = instances.candidates(rule.triggers).updated(position, List((term, 0)))
          found <- Forward.instances(classes, rule, candidates)
        yield found
      found.distinct.foldLeft(this): (ctx, pair) =>
        val (instance, generation) = pair
        Debug.count("simplify instance at an atom")
        ctx.derive(instance, generation)

  // whether `phi` fails in the context, also if the context is inconsistent
  def denied(phi: Expr): Boolean =
    phi == False || implied(Simplify.not(phi))

  // checked once per context: a disequation of terms in one class is checked here, not at each merge
  lazy val inconsistent: Boolean =
    conflict || linear.inconsistent || literals.exists:
      case Not(Eq(left, right)) => classes.equal(left, right)
      case _                    => false

object Context:
  // the applications that formulas mention outside quantifiers, at which the triggers of forward rules match
  def terms(phis: List[Expr]): List[App] =
    val terms =
      for
        phi <- phis
        case term @ App(_, _, _, args) <- Simplify.subterms(phi)
        if args.nonEmpty
      yield term
    terms.distinct

  val empty =
    Context(Classes.empty, Simplex.empty, Set(), Set(), Map(), false, Set(), Rules.empty, Instances.empty)

  // whether a quantified fact is a clause whose literals are atoms, whose instances are decided literal by literal
  def literals(phi: Expr): Boolean =
    phi match
      case Clause(ys, ant, suc) => ys.nonEmpty && (ant ++ suc).forall(Clause.isAtomic)

  // the facts of arithmetic on the atoms of a constraint that the simplex does not know, since it takes products and
  // remainders for atoms of their own: 0 <= a mod n <= |n| - 1 for a literal n, and 0 <= x * x, also x <= x * x and
  // -x <= x * x on Int, as x * (x - 1) and x * (x + 1) are products of neighbours, one of which is even, not negative
  def bounds(con: Constraint[List[Expr]]): List[Constraint[List[Expr]]] =
    con.form.coeffs.keys.toList.flatMap:
      case factors @ List(Ints.mod(_, Lit(n: BigInt, _))) if n != 0 =>
        List(
          Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false),
          Constraint(Linear(Rational(n.abs - 1), Map(factors -> Rational(-1))), false)
        )

      // n * (a div n) <= a <= n * (a div n) + n - 1 for a literal n > 0, over the monomials of a
      case factors @ List(Ints.div(arg, Lit(n: BigInt, _))) if n > 0 =>
        val (const, monos) = Poly.normalize(Poly.from(Ints.ring, arg))
        val coeffs = monos.map((coeff, fs) => (fs, coeff)).toMap
        def plus(a: Map[List[Expr], Rational], b: Map[List[Expr], Rational]) =
          (a.keySet ++ b.keySet).map(k => k -> (a.getOrElse(k, Rational(0)) + b.getOrElse(k, Rational(0)))).toMap.filter(!_._2.isZero)
        val quotient = Map(factors -> Rational(n))
        List(
          Constraint(Linear(const, plus(coeffs, quotient.view.mapValues(-_).toMap)), false),
          Constraint(Linear(Rational(n - 1) - const, plus(quotient, coeffs.view.mapValues(-_).toMap)), false)
        )

      case factors @ List(x, y) if x == y && x.typ == Sort.int =>
        List(
          Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false),
          Constraint(Linear(Rational(0), Map(factors -> Rational(1), List(x) -> Rational(-1))), false),
          Constraint(Linear(Rational(0), Map(factors -> Rational(1), List(x) -> Rational(1))), false)
        )

      case factors @ List(x, y) if x == y =>
        List(Constraint(Linear(Rational(0), Map(factors -> Rational(1))), false))

      case _ =>
        Nil

  // the equation x = t as a solution of x, a variable or constant, by a term of arithmetic whose factors are less than
  // x (see Order), as Poly.eq solves an equation for its greatest variable, so that substituting solutions replaces
  // terms by lesser ones, which terminates, rather than solutions in terms of each other in turn
  def solution(x: Expr, t: Expr): Option[(Expr, Expr)] =
    Ring(x.typ) match
      case Some(ring) if Classes.rank(x) == 1 && t.isArith =>
        val (_, monos) = Poly.read(ring, t)
        if monos.forall((_, factors) => factors.forall(Order.less(_, x)))
        then Some(x -> t)
        else None

      case _ =>
        None

// the linear constraint of a comparison in normal form (see Poly.constraint)
object Comparison:
  def unapply(phi: Expr): Option[Constraint[List[Expr]]] =
    phi match
      case Ints.lt(left, right)  => Some(Poly.constraint(Ints.ring, left, right, true))
      case Ints.le(left, right)  => Some(Poly.constraint(Ints.ring, left, right, false))
      case Reals.lt(left, right) => Some(Poly.constraint(Reals.ring, left, right, true))
      case Reals.le(left, right) => Some(Poly.constraint(Reals.ring, left, right, false))
      case _                     => None
