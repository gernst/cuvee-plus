package util

// a linear form c + Σ aᵢ·xᵢ over atoms of type A, the coefficients without zeros
case class Linear[A](const: Rational, coeffs: Map[A, Rational]):
  def unary_- : Linear[A] =
    Linear(-const, coeffs.view.mapValues(-_).toMap)

object Linear:
  // the form with the coefficients `coeffs`, those that are zero dropped and those of equal atoms added
  def apply[A](const: Rational, coeffs: List[(A, Rational)]): Linear[A] =
    val summed = coeffs.groupMapReduce(_._1)(_._2)(_ + _)
    Linear(const, summed.filter((_, a) => !a.isZero))

// the constraint 0 <= form, or 0 < form if strict
case class Constraint[A](form: Linear[A], strict: Boolean):
  // the truth value of a constraint without atoms
  def holds: Option[Boolean] =
    if form.coeffs.nonEmpty
    then None
    else if strict
    then Some(form.const.isPositive)
    else Some(!form.const.isNegative)

  // the negation: not 0 <= f is 0 < -f, not 0 < f is 0 <= -f
  def negate: Constraint[A] =
    Constraint(-form, !strict)

// a rational c + d·δ with an infinitesimal δ > 0, by which strict bounds are expressed as non-strict ones (Dutertre
// and de Moura, A Fast Linear-Arithmetic Solver for DPLL(T), 2006)
case class Delta(c: Rational, d: Rational):
  def +(that: Delta) = Delta(c + that.c, d + that.d)
  def -(that: Delta) = Delta(c - that.c, d - that.d)
  def *(r: Rational) = Delta(c * r, d * r)
  def unary_- = Delta(-c, -d)

  def <(that: Delta): Boolean =
    c < that.c || (c == that.c && d < that.d)

  def <=(that: Delta): Boolean =
    this < that || this == that

object Delta:
  val zero = Delta(Rational(0), Rational(0))

// the general simplex over the rationals for the satisfiability of a conjunction of linear constraints over atoms of
// type A, independent of what the atoms are (copied from prove.Simplex, generic in the atoms): each distinct linear
// part Σ aᵢ xᵢ of the constraints is a slack variable with the bounds that the constraints give it, the atoms are the
// non-basic variables initially, and check pivots by Bland's rule until all basic variables are within their bounds
// (satisfiable) or some basic variable can not be fixed (unsatisfiable); strict bounds use Delta; nothing is known about
// integers, rounding and tightening are the client's;
// persistent: a constraint is added to the solved tableau and pivots from there, so that states that extend one
// another share the work; variables are indices, the atoms and the slacks, one per distinct linear part, scaled such
// that the coefficient of its least atom (by the order of A) is positive; `rows` maps the basic variables to their rows
// over the non-basic ones; the non-basic variables satisfy their bounds throughout, since a basic variable leaves the
// basis at the bound it violated
case class Simplex[A](
    atoms: Map[A, Int],
    slacks: Map[Map[A, Rational], Int],
    lower: Map[Int, Delta],
    upper: Map[Int, Delta],
    value: Map[Int, Delta],
    rows: Map[Int, Map[Int, Rational]],
    sat: Boolean
)(using order: Ordering[A]):
  def size = atoms.size + slacks.size

  def inconsistent: Boolean =
    !sat

  // whether the constraints imply `con`: adding its negation is unsatisfiable
  def implied(con: Constraint[A]): Boolean =
    !sat || add(con.negate).inconsistent

  def add(cons: List[Constraint[A]]): Simplex[A] =
    cons.foldLeft(this)(_.add(_))

  // 0 <= c + lin is lin >= -c (lower bound), and lin <= c if the linear part was negated (upper bound); strict bounds
  // are offset by δ; a constraint without atoms holds or contradicts on its own
  def add(con: Constraint[A]): Simplex[A] =
    con.holds match
      case _ if !sat   => this
      case Some(true)  => this
      case Some(false) => copy(sat = false)
      case None        =>
        val (lin, negated) = Simplex.linear(con.form)
        val delta = if con.strict then Rational(1) else Rational(0)
        val simplex = withSlack(lin)
        val s = simplex.slacks(lin)
        if !negated
        then
          val bound = Delta(-con.form.const, delta)
          if simplex.lower.get(s).exists(bound <= _) then simplex else simplex.bounded(s, Some(bound), None)
        else
          val bound = Delta(con.form.const, -delta)
          if simplex.upper.get(s).exists(_ <= bound) then simplex else simplex.bounded(s, None, Some(bound))

  // the bounds that the constraints give a linear part directly, as the bounds of its slack, if any (see linear)
  def bounds(lin: Map[A, Rational]): (Option[Delta], Option[Delta]) =
    slacks.get(lin) match
      case Some(s) => (lower.get(s), upper.get(s))
      case None    => (None, None)

  // the slack of the linear part `lin`, with fresh non-basic atoms of value 0, and its row over the non-basic
  // variables, where the atoms that are basic are replaced by their rows
  def withSlack(lin: Map[A, Rational]): Simplex[A] =
    if slacks.contains(lin)
    then this
    else
      val fresh = lin.keys.toList.sorted.filterNot(atoms.contains)
      val atoms_ = atoms ++ fresh.zipWithIndex.map((x, i) => x -> (size + i))
      val value_ = value ++ fresh.indices.map(i => (size + i) -> Delta.zero)
      val row = lin.foldLeft(Map[Int, Rational]()): (row, coeff) =>
        val (x, a) = coeff
        val y = atoms_(x)
        rows.get(y) match
          case Some(r) => r.foldLeft(row) { case (row, (z, b)) => Simplex.plus(row, z, a * b) }
          case None    => Simplex.plus(row, y, a)
      val s = size + fresh.length
      val v = row.foldLeft(Delta.zero) { case (acc, (y, a)) => acc + value_(y) * a }
      copy(atoms = atoms_, slacks = slacks + (lin -> s), value = value_ + (s -> v), rows = rows + (s -> row))

  // the tightened bounds of `s`, a conflict if the lower one exceeds the upper one; a non-basic `s` outside the bound
  // moves onto it, and the basic variables of the rows that contain it follow; then the check of the basic variables
  // that may violate their bounds now: `s` if it is basic, otherwise those that followed it
  def bounded(s: Int, lo: Option[Delta], hi: Option[Delta]): Simplex[A] =
    val lower_ = lo.map(b => lower + (s -> b)).getOrElse(lower)
    val upper_ = hi.map(b => upper + (s -> b)).getOrElse(upper)
    if lower_.get(s).zip(upper_.get(s)).exists((l, h) => h < l)
    then copy(lower = lower_, upper = upper_, sat = false)
    else
      val target =
        if rows.contains(s) then None
        else lo.filter(value(s) < _).orElse(hi.filter(_ < value(s)))
      val bounded = copy(lower = lower_, upper = upper_)
      target match
        case None if rows.contains(s) =>
          bounded.check(Set(s))

        case None =>
          bounded

        case Some(b) =>
          val d = b - value(s)
          val followers = rows.filter((_, row) => row.contains(s))
          val value_ =
            followers.foldLeft(value + (s -> b)):
              case (value, (x, row)) => value + (x -> (value(x) + d * row(s)))
          bounded.copy(value = value_).check(followers.keySet)

  // pivots by Bland's rule until no basic variable violates its bounds (satisfiable) or one can not be fixed
  // (unsatisfiable): the least basic variable x that violates a bound, and the least non-basic variable y of its row
  // that can move x towards the bound, which terminates; x takes its bound, y enters the basis in place of x;
  // `touched` are the basic variables whose values or bounds changed since the last satisfiable state, the only ones
  // that may violate their bounds, among which the least violated one is the least of all
  @scala.annotation.tailrec
  final def check(touched: Set[Int]): Simplex[A] =
    touched.filter(x => rows.contains(x) && violated(x)).minOption match
      case None =>
        this

      case Some(x) =>
        val row = rows(x)
        val toLower = lower.get(x).exists(value(x) < _)
        val target = if toLower then lower(x) else upper(x)
        // to increase x, y may increase below its upper bound if its coefficient is positive, or decrease above its
        // lower bound if it is negative, and vice versa
        val candidates =
          for
            (y, a) <- row.toList.sortBy(_._1)
            if toLower && a.isPositive && upper.get(y).forall(value(y) < _)
            || toLower && a.isNegative && lower.get(y).forall(_ < value(y))
            || !toLower && a.isPositive && lower.get(y).forall(_ < value(y))
            || !toLower && a.isNegative && upper.get(y).forall(value(y) < _)
          yield y

        candidates match
          case Nil =>
            copy(sat = false)

          case y :: _ =>
            val followers = rows.filter((z, r) => z != x && r.contains(y)).keySet
            pivot(x, y, target).check(touched - x ++ followers + y)

  def violated(x: Int): Boolean =
    lower.get(x).exists(value(x) < _) || upper.get(x).exists(_ < value(x))

  // the basic variable x takes the value `target`, the non-basic y moves accordingly, as do the other basic variables
  // whose rows contain y; then x = ... + a y + ... is solved for y, which replaces y in those rows; only the rows and
  // values that change are updated
  def pivot(x: Int, y: Int, target: Delta): Simplex[A] =
    val row = rows(x)
    val a = row(y)
    val theta = (target - value(x)) * (Rational(1) / a)
    val others = rows.filter((z, r) => z != x && r.contains(y))

    val moved =
      others.foldLeft(value):
        case (value, (z, r)) => value + (z -> (value(z) + theta * r(y)))
    val value_ = moved + (x -> target) + (y -> (value(y) + theta))

    val rowy = (row - y).map((z, b) => z -> (-b / a)) + (x -> Rational(1) / a)
    val substituted =
      others.foldLeft(rows - x):
        case (rows, (z, r)) =>
          val c = r(y)
          val r_ = rowy.foldLeft(r - y):
            case (r, (w, b)) => Simplex.plus(r, w, c * b)
          rows + (z -> r_)
    val rows_ = substituted + (y -> rowy)

    copy(value = value_, rows = rows_)

object Simplex:
  def empty[A](using Ordering[A]): Simplex[A] =
    Simplex[A](Map(), Map(), Map(), Map(), Map(), Map(), sat = true)

  def satisfiable[A](cons: List[Constraint[A]])(using Ordering[A]): Boolean =
    !empty[A].add(cons).inconsistent

  // the linear part of a form, scaled such that the coefficient of its least atom is positive, and whether it was
  // negated for that
  def linear[A](form: Linear[A])(using order: Ordering[A]): (Map[A, Rational], Boolean) =
    val (_, a) = form.coeffs.minBy(_._1)
    if a.isNegative
    then (form.coeffs.view.mapValues(-_).toMap, true)
    else (form.coeffs, false)

  // the row with b added to the coefficient of z, without zero coefficients
  def plus(row: Map[Int, Rational], z: Int, b: Rational): Map[Int, Rational] =
    val c = row.getOrElse(z, Rational(0)) + b
    if c.isZero then row - z else row + (z -> c)
