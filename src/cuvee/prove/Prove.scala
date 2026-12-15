package cuvee.prove

import cuvee.Config
import cuvee.Debug
import cuvee.Error
import cuvee.sexpr
import cuvee.pipe.Transform
import cuvee.core._
import util.Rational

// the deduction engine of -prove (see doc/prove.md and doc/prove.md): the assertions and
// lemmas with the attribute :rw so far are rewrite rules and those with :fw forward lemmas (see Forward), which are
// kept as they are, as are function definitions, the goals and the other
// assertions are simplified under a context of congruence classes and linear constraints with these rules (see
// Simplify, Rewrite, Context), each with a fresh number of rewrite steps; goals that simplify to true are dropped;
// with -rules, the rules applied follow each assertion as (set-info :used ((name count) ...))
object Prove extends Transform:
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val rules = Rules.from(state, prefix ++ cmds)
    val forward = Forward.from(prefix ++ cmds)

    def fresh() = Context.empty(state).withRules(rules, config.steps).copy(forward = forward)

    // procedures are simplified by symbolic execution (see Slice)
    val cmds_ =
      for
        cmd <- cmds
        ctx = fresh()
        cmd_ <- cmd match
          case _ if cmd.isRule || Forward.is(cmd) => List(cmd)
          case _: DefineFun                      => List(cmd)
          case proc: DefineProc                  => List(stats(cmd)(Slice.simplify(config, state, rules, forward, proc)))
          case _                                 => stats(cmd)(Eval.counterexample(cases(config, state, fresh, Simplify.simplify(config, state, ctx, cmd), 4))) :: used(config, ctx, cmd)
        if !isTrivial(cmd_)
      yield cmd_

    (cmds_, last)

  // the counters of -debug stats of the work on one command, reported and reset after it (see Debug.count)
  def stats[A](cmd: Cmd)(work: => A): A =
    val start = System.currentTimeMillis
    val result = work
    Debug.stats(label(cmd), System.currentTimeMillis - start)
    result

  // a command by its name, if it has one, for the report of -debug stats
  def label(cmd: Cmd): String =
    cmd match
      case DefineProc(proc, _, _) => "procedure " + proc.name
      case Assert(justify, _, _, attrs) =>
        attrs.values[sexpr.Id]("named").headOption.map(id => justify.toString.toLowerCase + " " + id.text).getOrElse(justify.toString.toLowerCase)
      case _ => cmd.getClass.getSimpleName

  // a goal that remains is proved by cases (see alternatives), each case with a context of its own, at most `depth`
  // splits deep; it is kept as it is unless all cases hold, so that the output does not multiply
  def cases(config: Config, state: State, fresh: () => Context, cmd: Cmd, depth: Int): Cmd =
    cmd match
      case Assert(justify, params, phi, attrs) if depth > 0 =>
        val split = alternatives(fresh, phi)
        if split.isDefined then Debug.count("case split")
        split match
          case Some(phis) if phis.forall(phi_ => isTrivial(cases(config, state, fresh, Simplify.simplify(config, state, fresh(), Assert(justify, params, phi_, attrs)), depth - 1))) =>
            Assert(justify, params, True, attrs)

          case _ =>
            cmd

      case _ =>
        cmd

  // the goals whose conjunction is equivalent to forall xs. φ₁ && ... && φₙ ==> ψ, tried in this order:
  // - the cases of the first premise that is a disjunction of at most three formulas, e.g. n <= 0 || i + (n - 1) * c < b
  //   that the rules of mods introduce (in-de41);
  // - the cases c and !c of the first guard c of an update that a case split decides (see conditions), e.g. the
  //   guard tmp % 2 == 0 of the update of a loop that does not change tmp (diamond_1-1); -split does not reach into
  //   the updates of traces, but splits the other disjunctions and if-then-else itself;
  // - the cases i == j and i != j of the first read after a write a[i := v][j] whose indices are free in the goal
  //   (see reads), e.g. a[3 := w][j] for an open j;
  // - the cases x % m == 0, ..., x % m == m - 1 of the first remainder by a literal 2 <= m <= 4 whose variables are
  //   free in the goal, which the simplex does not enumerate, since it is rational (see remainders), e.g. the goal
  //   !(tmp % 2 == 0) ==> tmp % 2 == 1 of the odd case of diamond_1-1;
  // - the cases x == l and x == l + 1 of the first integer variable of the goal that the premises bound to two values
  //   (see interval), whose terms the simplex does not evaluate, e.g. c * c * c == c for 0 <= c <= k <= 1 (ps3-ll)
  def alternatives(fresh: () => Context, phi: Expr): Option[List[Expr]] =
    phi match
      case All(xs, body) =>
        alternatives(fresh, body).map(_.map(All(xs, _)))

      case _ =>
        val (premises, concl) =
          phi match
            case Imp(ante, concl) => (And.flatten(ante), concl)
            case _                => (Nil, phi)

        premises.indexWhere(premise => Or.flatten(premise).length.min(4) match { case 2 | 3 => true; case _ => false }) match
          case -1 =>
            conditions(phi, phi.free) match
              case c :: _ =>
                Some(List(Imp(And(premises :+ c), concl), Imp(And(premises :+ Not(c)), concl)))

              case Nil =>
                reads(phi, phi.free) match
                  case c :: _ =>
                    Some(List(Imp(And(premises :+ c), concl), Imp(And(premises :+ Not(c)), concl)))

                  case Nil =>
                    remainders(phi, phi.free).headOption match
                      case Some((r, m)) =>
                        Some(for i <- List.range(BigInt(0), m) yield Imp(And(premises :+ Eq(r, Ints.num(i))), concl))

                      case None =>
                        for (x, l) <- interval(fresh, premises, phi)
                        yield for v <- List(l, (l + Poly.one).normalize) yield Imp(And(premises :+ Eq(x, v.toExpr(Ints.ring))), concl)

          case i =>
            Some(for disjunct <- Or.flatten(premises(i)) yield Imp(And(premises.patch(i, List(disjunct), 1)), concl))

  // the first integer variable x of `phi` and a lower bound l of it such that the premises imply x <= l + 1, i.e., x
  // has two values; the candidates of l are the bounds of the premises in which x has coefficient 1, a term without x,
  // e.g. 0 of 0 <= c, and the upper bound is decided in the context of the premises, e.g. c <= k <= 1
  def interval(fresh: () => Context, premises: List[Expr], phi: Expr): Option[(Var, Poly)] =
    val ctx = fresh().assume(premises, Nil)
    if ctx.inconsistent
    then None
    else
      val found =
        for
          x <- phi.free.toList.sortBy(_.toString) if x.typ == Sort.int
          premise <- premises
          l <- lower(premise, x)
          if ctx.implied(Ints.le(Poly.atom(x).toExpr(Ints.ring), (l + Poly.one).normalize.toExpr(Ints.ring)))
        yield (x, l)
      found.headOption

  // the lower bound of x that a comparison states, if x has coefficient 1 in it: 0 <= x + p gives -p
  def lower(premise: Expr, x: Var): Option[Poly] =
    val diff =
      premise match
        case Ints.le(a, b) => Some(Arith.toPoly(Ints.ring, b) - Arith.toPoly(Ints.ring, a))
        case Ints.lt(a, b) => Some(Arith.toPoly(Ints.ring, b) - Arith.toPoly(Ints.ring, a) - Poly.one)
        case _             => None
    for
      d <- diff.map(_.normalize)
      mono <- d.monos.find(m => m.atoms == List((x, BigInt(1))) && m.factor == Rational(1))
      rest = (d - Poly(Rational(0), List(mono))).normalize
      if !rest.monos.exists(_.atoms.exists((atom, _) => atom.free.contains(x)))
    yield (Poly.zero - rest).normalize

  // the equations i == j of the indices of the reads after writes a[i := v][j] in `expr` whose variables are among
  // `outer`, which the simplifier did not decide (see Simplify.select): each case gives the read its value
  def reads(expr: Expr, outer: Set[Var]): List[Expr] =
    val found = collection.mutable.ListBuffer[Expr]()

    def visit(expr: Expr): Expr =
      expr match
        case Select(Store(_, i, _), j) if i != j && (i.free ++ j.free).nonEmpty && (i.free ++ j.free).subsetOf(outer) =>
          found += Eq(i, j)
        case _ =>
      expr.map(visit)

    visit(expr)
    found.toList.distinct

  // the remainders x % m by a literal 2 <= m <= 4 in `expr` whose variables are among `outer`, with m, whose values
  // are 0, ..., m - 1 (the remainder of SMT-LIB is not negative); of x without its constant, which decides those of
  // x + c as well (see Simplify.mod), e.g. one split on i % 2 for i % 2 and (i + 1) % 2
  def remainders(expr: Expr, outer: Set[Var]): List[(Expr, BigInt)] =
    val found = collection.mutable.ListBuffer[(Expr, BigInt)]()

    def visit(expr: Expr): Expr =
      expr match
        case Ints.mod(arg, k @ Ints.num(m: BigInt)) if 2 <= m && m <= 4 && arg.free.nonEmpty && arg.free.subsetOf(outer) =>
          val poly = Arith.toPoly(Ints.ring, arg).normalize
          val base = (poly - Poly.const(poly.const)).normalize
          found += ((Ints.mod(base.toExpr(Ints.ring), k), m))
        case _ =>
      expr.map(visit)

    visit(expr)
    found.toList.distinct

  // the conditions of `expr` that a case split may decide, in the order of their occurrence: the atoms of the guards
  // of updates whose variables are among `outer`, i.e., that depend on no bound variable of a trace or a quantifier,
  // such that each case fixes the branch everywhere, e.g. tmp % 2 == 0 in the update of a loop that does not change
  // tmp
  def conditions(expr: Expr, outer: Set[Var]): List[Expr] =
    val found = collection.mutable.ListBuffer[Expr]()

    def atoms(cond: Expr): Unit =
      for conjunct <- And.flatten(cond)
      do
        val atom = conjunct match { case Not(arg) => arg; case _ => conjunct }
        if atom != True && atom != False && atom.free.nonEmpty && atom.free.subsetOf(outer) then found += atom

    def visit(expr: Expr): Expr =
      expr match
        case Eps(upds) => upds.foreach(upd => atoms(upd.cond))
        case _         =>
      expr.map(visit)

    visit(expr)
    found.toList.distinct

  def used(config: Config, ctx: Context, cmd: Cmd): List[Cmd] =
    cmd match
      case _: Assert if config.rules =>
        val counts = ctx.applied.value.toList.groupMapReduce(_._1)(_._2)(_ + _).toList.sorted
        if counts.isEmpty then Nil
        else List(SetInfo("used", counts.map((name, n) => List(sexpr.Id(name), sexpr.Num(n.toString)))))

      case _ =>
        Nil

  def isTrivial(cmd: Cmd) =
    cmd match
      case Assert(_, _, True, _) => true
      case _                     => false

// -normalize: the normalization of -prove into clauses (see Normalize) and nothing else, e.g. to inspect the goals as
// the simplifier first sees them; rules and forward lemmas are kept as they are, like in Prove, and goals that
// normalize to true are kept as well
object Normalizing extends Transform:
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val cmds_ =
      for cmd <- cmds
      yield cmd match
        case _ if cmd.isRule || Forward.is(cmd)   => cmd
        case Assert(justify, params, phi, attrs) => Assert(justify, params, Normalize(phi), attrs)
        case _                                   => cmd

    (cmds_, last)
