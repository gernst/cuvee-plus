package cuvee.simplify.seqn

import util.Constraint
import util.Delta
import util.Linear
import util.Rational

// a variable of the simplex: an atom of the constraints, or the slack of a linear part over atoms, scaled such that
// the coefficient of its least atom is positive (see Simplex.linear)
enum Variable[A]:
  case Atom(atom: A)
  case Slack(lin: Map[A, Rational])

  // variables are keys of all maps of the simplex, and a slack's linear part is large
  override lazy val hashCode: Int =
    scala.runtime.ScalaRunTime._hashCode(this)

// the general simplex over the rationals (Dutertre and de Moura, A Fast Linear-Arithmetic Solver for DPLL(T), CAV 2006)
// for the satisfiability of a conjunction of linear constraints over atoms, e.g. the monomials of polynomials: each
// distinct linear part is a slack variable bounded by the constraints, the atoms are non-basic at first, and `check`
// pivots by Bland's rule until all basic variables are within their bounds or one cannot be fixed; strict bounds by δ;
// integers are the client's (see Poly);
// persistent: a state is a value, a constraint added to it pivots from its solved tableau, so that the states of the
// frames of a sequent share their work; `order` numbers the variables in the order they appeared, which Bland's rule
// follows; `rows` are the basic variables over the non-basic ones; non-basic variables satisfy their bounds throughout;
// `lower` and `upper` are the bounds in force, the tightest of `lowers` and `uppers`, which are the bounds that the
// constraints gave each variable, one per constraint, so that a constraint can be removed and the others still bound
// its linear part (see remove)
case class Simplex[A](
    order: Map[Variable[A], Int],
    lower: Map[Variable[A], Delta],
    upper: Map[Variable[A], Delta],
    lowers: Map[Variable[A], List[Delta]],
    uppers: Map[Variable[A], List[Delta]],
    value: Map[Variable[A], Delta],
    rows: Map[Variable[A], Map[Variable[A], Rational]],
    sat: Boolean
)(using atoms: Ordering[A]):
  def inconsistent: Boolean =
    !sat

  // whether the constraints imply `con`: its negation added is unsatisfiable
  def implied(con: Constraint[A]): Boolean =
    !sat || add(con.negate).inconsistent

  // whether the other constraints imply `con`, one of the constraints (see Theories.redundant): `con` removed, the
  // others decide it by implication; a constraint whose bound is not among those recorded, e.g. one that was added
  // while the constraints were inconsistent, is not redundant, since nothing could be removed for it
  def redundant(con: Constraint[A]): Boolean =
    con.holds match
      case Some(true) => true
      case Some(_)    => false
      case None =>
        remove(con) match
          case Some(others) => sat && others.implied(con)
          case None         => false

  // the constraints without `con`: one bound that it gave its linear part removed, the tightest of the others in force;
  // the tableau and the assignment stay as they are, since the bounds in force get no tighter and the assignment
  // satisfied them; none if `con` gave no such bound
  def remove(con: Constraint[A]): Option[Simplex[A]] =
    val (lin, negated, bound) = Simplex.bound(con)
    val s = Variable.Slack(lin)
    val recorded = if negated then uppers.getOrElse(s, Nil) else lowers.getOrElse(s, Nil)
    val index = recorded.indexOf(bound)
    if index < 0
    then None
    else
      val rest = recorded.patch(index, Nil, 1)
      if negated
      then
        val tightest = rest.reduceOption((a, b) => if a <= b then a else b)
        val upper_ = tightest.map(b => upper + (s -> b)).getOrElse(upper - s)
        val uppers_ = if rest.isEmpty then uppers - s else uppers + (s -> rest)
        Some(copy(upper = upper_, uppers = uppers_))
      else
        val tightest = rest.reduceOption((a, b) => if a <= b then b else a)
        val lower_ = tightest.map(b => lower + (s -> b)).getOrElse(lower - s)
        val lowers_ = if rest.isEmpty then lowers - s else lowers + (s -> rest)
        Some(copy(lower = lower_, lowers = lowers_))

  def add(cons: List[Constraint[A]]): Simplex[A] =
    cons.foldLeft(this)(_.add(_))

  // a constraint without atoms holds or contradicts on its own, others bound their linear part (see Simplex.bound);
  // the bound is recorded, also if it is not the tightest, so that it can be removed again (see remove)
  def add(con: Constraint[A]): Simplex[A] =
    con.holds match
      case _ if !sat   => this
      case Some(true)  => this
      case Some(false) => copy(sat = false)
      case None =>
        val (lin, negated, bound) = Simplex.bound(con)
        val s = Variable.Slack(lin)
        val simplex = slack(lin)
        if !negated
        then
          val recorded = simplex.copy(lowers = lowers + (s -> (bound :: lowers.getOrElse(s, Nil))))
          if simplex.lower.get(s).exists(bound <= _) then recorded else recorded.bounded(s, Some(bound), None)
        else
          val recorded = simplex.copy(uppers = uppers + (s -> (bound :: uppers.getOrElse(s, Nil))))
          if simplex.upper.get(s).exists(_ <= bound) then recorded else recorded.bounded(s, None, Some(bound))

  // the bounds that the constraints give a linear part directly, if it is one (see linear)
  def bounds(lin: Map[A, Rational]): (Option[Delta], Option[Delta]) =
    val s = Variable.Slack(lin)
    (lower.get(s), upper.get(s))

  // the slack of a linear part, with its atoms that are new as non-basic variables of value 0, and its row over the
  // non-basic variables, where atoms that are basic are replaced by their rows
  def slack(lin: Map[A, Rational]): Simplex[A] =
    val s = Variable.Slack(lin)
    if order.contains(s)
    then this
    else
      val fresh =
        for
          x <- lin.keys.toList.sorted
          if !order.contains(Variable.Atom(x))
        yield Variable.Atom(x)
      val numbered = (fresh :+ s).zipWithIndex.map((x, i) => x -> (order.size + i))
      val value_ = value ++ fresh.map(_ -> Delta.zero)
      val row =
        lin.foldLeft(Map[Variable[A], Rational]()): (row, coeff) =>
          val (x, a) = coeff
          val y = Variable.Atom(x)
          rows.get(y) match
            case Some(r) => r.foldLeft(row)((row, entry) => Simplex.plus(row, entry._1, a * entry._2))
            case None    => Simplex.plus(row, y, a)
      val v = row.foldLeft(Delta.zero)((sum, entry) => sum + value_(entry._1) * entry._2)
      copy(order = order ++ numbered, value = value_ + (s -> v), rows = rows + (s -> row))

  // the tightened bounds of `s`, a conflict if they cross; a non-basic `s` outside them moves onto the bound, the basic
  // variables whose rows contain it follow, and those are checked, or `s` itself if it is basic
  def bounded(s: Variable[A], lo: Option[Delta], hi: Option[Delta]): Simplex[A] =
    val lower_ = lo.map(b => lower + (s -> b)).getOrElse(lower)
    val upper_ = hi.map(b => upper + (s -> b)).getOrElse(upper)
    if lower_.get(s).zip(upper_.get(s)).exists((l, h) => h < l)
    then copy(lower = lower_, upper = upper_, sat = false)
    else
      val bounded = copy(lower = lower_, upper = upper_)
      if rows.contains(s)
      then bounded.check(Set(s))
      else
        val target = lo.filter(value(s) < _).orElse(hi.filter(_ < value(s)))
        target match
          case None =>
            bounded

          case Some(b) =>
            val d = b - value(s)
            val followers =
              for
                (x, row) <- rows
                if row.contains(s)
              yield (x, row(s))
            val value_ =
              followers.foldLeft(value + (s -> b)): (value, follower) =>
                val (x, a) = follower
                value + (x -> (value(x) + d * a))
            bounded.copy(value = value_).check(followers.keySet)

  // pivots by Bland's rule until no basic variable violates its bounds or one cannot be fixed: the least basic
  // variable x that violates a bound, and the least non-basic variable y of its row that can move x towards it; x takes
  // its bound, y enters the basis; `touched` are the basic variables whose values or bounds changed, the only ones that
  // may violate their bounds
  @scala.annotation.tailrec
  final def check(touched: Set[Variable[A]]): Simplex[A] =
    val violated =
      for
        x <- touched
        if rows.contains(x) && violates(x)
      yield x
    violated.minByOption(order) match
      case None =>
        this

      case Some(x) =>
        val toLower = lower.get(x).exists(value(x) < _)
        val target = if toLower then lower(x) else upper(x)

        // to increase x, y may increase below its upper bound if its coefficient is positive, or decrease above its
        // lower bound if it is negative, and vice versa
        val candidates =
          for
            (y, a) <- rows(x).toList
            if toLower && a.isPositive && upper.get(y).forall(value(y) < _)
              || toLower && a.isNegative && lower.get(y).forall(_ < value(y))
              || !toLower && a.isPositive && lower.get(y).forall(_ < value(y))
              || !toLower && a.isNegative && upper.get(y).forall(value(y) < _)
          yield y

        candidates.minByOption(order) match
          case None =>
            copy(sat = false)

          case Some(y) =>
            val followers =
              for
                (z, row) <- rows
                if z != x && row.contains(y)
              yield z
            pivot(x, y, target).check(touched - x ++ followers + y)

  def violates(x: Variable[A]): Boolean =
    lower.get(x).exists(value(x) < _) || upper.get(x).exists(_ < value(x))

  // the basic x takes the value `target`, the non-basic y moves accordingly, and the basic variables whose rows contain
  // y; then x = ... + a y + ... is solved for y, which replaces y in those rows
  def pivot(x: Variable[A], y: Variable[A], target: Delta): Simplex[A] =
    val row = rows(x)
    val a = row(y)
    val theta = (target - value(x)) * (Rational(1) / a)
    val others =
      for
        (z, r) <- rows
        if z != x && r.contains(y)
      yield (z, r)

    val moved =
      others.foldLeft(value): (value, other) =>
        val (z, r) = other
        value + (z -> (value(z) + theta * r(y)))
    val value_ = moved + (x -> target) + (y -> (value(y) + theta))

    val solved =
      for (z, b) <- row - y
      yield z -> (-b / a)
    val rowy = solved + (x -> Rational(1) / a)
    val substituted =
      others.foldLeft(rows - x): (rows, other) =>
        val (z, r) = other
        val c = r(y)
        val r_ = rowy.foldLeft(r - y)((r, entry) => Simplex.plus(r, entry._1, c * entry._2))
        rows + (z -> r_)

    copy(value = value_, rows = substituted + (y -> rowy))

object Simplex:
  def empty[A](using Ordering[A]): Simplex[A] =
    Simplex[A](Map(), Map(), Map(), Map(), Map(), Map(), Map(), true)

  // the bound that a constraint gives its linear part (see linear): 0 <= c + lin bounds lin from below by -c, and
  // lin <= c if the linear part was negated; strict bounds by δ
  def bound[A](con: Constraint[A])(using atoms: Ordering[A]): (Map[A, Rational], Boolean, Delta) =
    val (lin, negated) = linear(con.form)
    val delta = if con.strict then Rational(1) else Rational(0)
    if negated
    then (lin, true, Delta(con.form.const, -delta))
    else (lin, false, Delta(-con.form.const, delta))

  // the linear part of a form, scaled such that the coefficient of its least atom is positive, and whether it was
  // negated for that
  def linear[A](form: Linear[A])(using atoms: Ordering[A]): (Map[A, Rational], Boolean) =
    val (_, a) = form.coeffs.minBy(_._1)
    if a.isNegative
    then
      val negated =
        for (x, b) <- form.coeffs
        yield x -> -b
      (negated, true)
    else (form.coeffs, false)

  // the row with b added to the coefficient of z, without zero coefficients
  def plus[V](row: Map[V, Rational], z: V, b: Rational): Map[V, Rational] =
    val c = row.getOrElse(z, Rational(0)) + b
    if c.isZero then row - z else row + (z -> c)
