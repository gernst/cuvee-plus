package cuvee.simplify

import cuvee.Config
import cuvee.pipe.Transform
import cuvee.core._

// the new simplifier (ideas/simplify.md): goals are formulas in one canonical normal form, simplified by a context-free
// round and contextual rounds; the other commands are kept as they are
object Simplify extends Transform:
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val cmds_ =
      for cmd <- cmds
      yield cmd match
        case Assert(justify, params, phi, attrs) =>
          Assert(justify, params, simplify(config, state, phi), attrs)

        case _ =>
          cmd

    (cmds_, last)

  // the formula simplified: its first normal form with its bound variables named by their levels (see Renumber), since
  // the names are global to the formula, then simplified in a loop
  def simplify(config: Config, state: State, phi: Expr): Expr =
    loop(config, state, Renumber.renumber(Normalize.normalize(phi)))

  // the formula in normal form (see Normalize) simplified in context (see round), as long as it changes, since a round
  // may give formulas that are no longer in normal form, e.g. an atom decided to true
  def loop(config: Config, state: State, phi: Expr): Expr =
    val phi_ = round(config, state, Normalize.normalize(phi))
    if phi_ == phi
    then phi
    else loop(config, state, phi_)

  // one contextual round over a formula in normal form: each entry of each clause simplified in the context of the
  // others (see simplify)
  def round(config: Config, state: State, phi: Expr): Expr =
    simplify(config, state, Context.empty, phi)

  // `expr` simplified assuming the facts of `ctx`: a formula that the context decides is true or false, other
  // expressions are simplified by their kind (see once)
  def simplify(config: Config, state: State, ctx: Context, expr: Expr): Expr =
    if expr.typ == Sort.bool && ctx.implied(expr) then True
    else if expr.typ == Sort.bool && ctx.denied(expr) then False
    else once(config, state, ctx, expr)

  def simplify(config: Config, state: State, ctx: Context, exprs: List[Expr]): List[Expr] =
    exprs.map(simplify(config, state, ctx, _))

  // one step by the kind of `expr`, which only does what depends on the context, since the rules that do not are
  // those of the normal form, which the loop restores after each round (see loop): the entries of a clause, the
  // conjuncts of a conjunction, and the disjuncts of a disjunction are simplified one after the other in the context
  // of the others (see nary); the test of ite, the guard of a case of a choice, and the condition of a case of a match
  // are facts in its branch or result; the arguments of the other expressions are simplified in the same context; the
  // combinators of trace equation systems are kept
  def once(config: Config, state: State, ctx: Context, expr: Expr): Expr =
    expr match
      // the antecedents in the context of the negated succedents, then the succedents in that of the antecedents
      case Imp(ant, suc) =>
        val ant_ = simplify(config, state, ctx.deny(suc), ant)
        val suc_ = simplify(config, state, ctx.assume(ant_), suc)
        Imp(ant_, suc_)

      case And(phis) =>
        val phis_ = nary(config, state, ctx, Nil, phis, true)
        And(phis_)

      case Or(phis) =>
        val phis_ = nary(config, state, ctx, Nil, phis, false)
        Or(phis_)

      case Ite(test, left, right) =>
        val test_ = simplify(config, state, ctx, test)
        val left_ = simplify(config, state, ctx.assume(test_), left)
        val right_ = simplify(config, state, ctx.deny(test_), right)
        Ite(test_, left_, right_)

      case Eps(updates) =>
        val updates_ = updates.map(upd(config, state, ctx, _))
        Eps(updates_)

      case Match(arg, cases) =>
        val arg_ = simplify(config, state, ctx, arg)
        val cases_ = cases.map(case_(config, state, ctx, _))
        Match(arg_, cases_)

      case _: Var | _: Lit =>
        expr

      case Bind(quant, bound, body) =>
        val body_ = simplify(config, state, ctx, body)
        Bind(quant, bound, body_)

      case Distinct(exprs) =>
        val exprs_ = simplify(config, state, ctx, exprs)
        Distinct(exprs_)

      case Is(arg, fun) =>
        val arg_ = simplify(config, state, ctx, arg)
        Is(arg_, fun)

      case As(arg, typ) =>
        val arg_ = simplify(config, state, ctx, arg)
        As(arg_, typ)

      case Diff(xs, arg) =>
        val arg_ = simplify(config, state, ctx, arg)
        Diff(xs, arg_)

      case Old(arg) =>
        val arg_ = simplify(config, state, ctx, arg)
        Old(arg_)

      case Prop(op, args) =>
        val args_ = simplify(config, state, ctx, args)
        Prop(op, args_)

      case Lam(bound, body, typ) =>
        val body_ = simplify(config, state, ctx, body)
        Lam(bound, body_, typ)

      case Let(bound, args, body) =>
        val args_ = simplify(config, state, ctx, args)
        val body_ = simplify(config, state, ctx, body)
        Let(bound, args_, body_)

      // applications of functions, also of the builtin ones, e.g. equations, comparisons, arithmetic, and arrays
      case App(fun, inst, typ, args) =>
        val args_ = simplify(config, state, ctx, args)
        App(fun, inst, typ, args_)

      // the combinators of trace equation systems and recursive functions
      case _ =>
        expr

  // a case of a choice, its guard simplified, and its result under the guard
  def upd(config: Config, state: State, ctx: Context, upd: Upd): Upd =
    val Upd(cond, rhs) = upd
    val cond_ = simplify(config, state, ctx, cond)
    val rhs_ = simplify(config, state, ctx.assume(cond_), rhs)
    Upd(cond_, rhs_)

  // a case of a match, its condition simplified, and its body under the condition; the variables of its pattern keep
  // their names
  def case_(config: Config, state: State, ctx: Context, cs: Case): Case =
    val Case(pat, body, cond) = cs
    val cond_ = simplify(config, state, ctx, cond)
    val body_ = simplify(config, state, ctx.assume(cond_), body)
    Case(pat, body_, cond_)

  // the formulas `phis` simplified one after the other, each in the context of the others, those simplified already
  // (`done`, reversed) and those still to come: as facts if `positive` (antecedents, conjuncts), negated otherwise
  // (succedents, disjuncts); each step is an equivalence, so two of them cannot make each other true
  def nary(config: Config, state: State, ctx: Context, done: List[Expr], phis: List[Expr], positive: Boolean): List[Expr] =
    phis match
      case Nil =>
        done.reverse

      case phi :: rest =>
        val others = done ++ rest
        val ctx_ = if positive then ctx.assume(others) else ctx.deny(others)
        val phi_ = simplify(config, state, ctx_, phi)
        nary(config, state, ctx, phi_ :: done, rest, positive)
