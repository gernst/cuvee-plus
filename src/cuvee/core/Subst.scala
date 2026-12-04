package cuvee.core

import scala.annotation.targetName

import cuvee.Error

// substitutions of type parameters by types and of variables by expressions,
// built from lists of the same length, or as fresh renamings
object Subst:
  val empty =
    Subst(Map(), Map())

  @targetName("Subst.freshParams")
  def fresh(params: Iterable[Param]): Subst[Param, Nothing] =
    val params_ = params.toList
    from(params_, params_.fresh)

  @targetName("Subst.fromParams")
  def from[T <: Type](params: List[Param], types: List[T]): Subst[T, Nothing] =
    Error.report("mismatching length", params, types):
      require(params.length == types.length)
    Subst(Map(params zip types*), Map())

  @targetName("Subst.freshVars")
  def fresh(vars: Iterable[Var]): Subst[Nothing, Expr] =
    val vars_ = vars.toList
    from(vars_, vars_.fresh)

  // fresh variables for `xs`, and the renaming to them
  def rename(xs: List[Var]): (List[Var], Subst[Nothing, Var]) =
    val xs_ = xs.fresh
    (xs_, from(xs, xs_))

  // fresh variables for those of `xs` that clash with `avoid`, the others are kept, and the renaming to them
  def rename(xs: List[Var], avoid: Set[Var]): (List[Var], Subst[Nothing, Var]) =
    val (_, re) = rename(xs.filter(avoid))
    (re.lhs(xs), re)

  @targetName("Subst.fromVars")
  def from[E <: Expr](vars: List[Var], exprs: List[E]): Subst[Nothing, E] =
    Error.report("mismatching length", vars, exprs):
      require(vars.length == exprs.length)
    Subst(Map(), Map(vars zip exprs*))

// a simultaneous substitution, applied to types, expressions, attributes, and programs,
// which renames bound variables that would capture the free variables of its range (see avoid);
// covariant, since T and E occur only in results, e.g. a renaming Subst[Nothing, Var] is a Subst[Type, Expr]
case class Subst[+T <: Type, +E <: Expr](params: Map[Param, T], vars: Map[Var, E]):
  // the instantiated type parameters, the substituted variables, and the free variables of the range
  def inst = params.keySet
  def bound = vars.keySet
  def free = vars.values.free

  @targetName("Subst.updateParam")
  def +[T_ >: T <: Type](pair: (Param, T_)): Subst[T_, E] =
    Subst(params + pair, vars)

  @targetName("Subst.updateVar")
  def +[E_ >: E <: Expr](pair: (Var, E_)): Subst[T, E_] =
    Subst(params, vars + pair)

  // the bindings of both substitutions, where those of `that` take precedence,
  // the result is the common supertype, e.g. a match Subst[Type, Expr] for a renaming Subst[Nothing, Var] added to it
  def ++[T_ >: T <: Type, E_ >: E <: Expr](that: Subst[T_, E_]): Subst[T_, E_] =
    Subst(params ++ that.params, vars ++ that.vars)

  // the substitution without the binding of `x`, which is kept as it is
  def -(x: Var) =
    Subst(params, vars - x)

  // the substitution without the bindings of `xs`
  def --(xs: Iterable[Var]) =
    Subst(params, vars -- xs)

  // the renaming of those of `bound` that would capture a free variable of the range, or one of `clash`,
  // and this substitution for the scope of `bound`, where `bound` is no longer substituted but renamed
  def avoid(bound: List[Var], clash: Set[Var] = free) =
    val (_, re) = Subst.rename(bound, clash)
    val rename = Subst(params, re.vars.map((x, x_) => (x, retype(x_))))
    val that = Subst(params, vars -- bound ++ rename.vars)

    (rename, that)

  def apply(p: Param): T | Param =
    params.getOrElse(p, p)

  // variables not in the domain keep their name but have the type parameters substituted
  def apply(x: Var): E | Var =
    vars.getOrElse(x, retype(x))

  // the variable with the type parameters of its type substituted
  def retype(x: Var): Var =
    Var(x.name, this(x.typ))

  def apply(typ: Type): Type =
    typ match
      case p: Param =>
        this(p)

      case Sort(con, args) =>
        Sort(con, this(args))

      case _: BitVec =>
        typ

  def apply(expr: Expr): Expr =
    expr match
      case x: Var =>
        this(x)

      case Lit(value, typ) =>
        Lit(value, this(typ))

      case App(fun, inst, typ, args) =>
        App(fun, this(inst), this(typ), this(args))

      case Distinct(exprs) =>
        Distinct(this(exprs))

      case Is(expr, fun) =>
        Is(this(expr), fun)

      case As(expr, typ) =>
        As(this(expr), this(typ))

      // the variables of a derivative can only be renamed, like assigned variables
      case Diff(xs, expr) =>
        Diff(lhs(xs), this(expr))

      case Old(expr) =>
        Old(this(expr))

      case Note(expr, attrs) =>
        Note(this(expr), attrs.map(this(_)))

      // a substitution inside of a temporal operator replaces the variables at all states of the trace, which is
      // what a renaming of state variables means, but not the effect of an assignment
      case Prop(op, args) =>
        Prop(op, this(args))

      case Bind(quant, bound, body) =>
        val (rename, that) = avoid(bound)
        Bind(quant, rename(bound), that(body))

      case Lam(bound, body, typ) =>
        val (rename, that) = avoid(bound)
        Lam(rename(bound), that(body), this(typ))

      // the accumulator and the bound variables of the combinators are renamed like those of binders
      case Trace(inits, deps, accs, bound, results) =>
        val (rename, that) = avoid(accs ++ bound)
        Trace(this(inits), this(deps), rename.lhs(accs), rename.lhs(bound), that(results))

      case Component(trace, i) =>
        Component(this(trace), i)

      case History(trace, i) =>
        History(this(trace), i)

      case Maps(deps, bound, update) =>
        val (rename, that) = avoid(bound)
        Maps(this(deps), rename.lhs(bound), that(update))

      case Invs(deps, bound, body) =>
        val (rename, that) = avoid(bound)
        Invs(this(deps), rename.lhs(bound), that(body))

      case Eps(updates) =>
        Eps(this(updates))

      case Let(bound, args, body) =>
        val (rename, that) = avoid(bound)
        Let(rename(bound), this(args), that(body))

      // the variables of each pattern are bound in its body and condition
      case Match(arg, cases) =>
        Match(this(arg), this(cases))

      // the variables of each pattern likewise, and the types of the function are substituted, except for its
      // type parameters, which are renamed if they would capture a type parameter of the range
      case Rec(fun, cases) =>
        val range = params.values.flatMap(_.params).toSet ++ vars.values.flatMap(_.params)
        val clash = fun.params.filter(range.contains)
        val rename = Subst.fresh(clash)
        val Rec(fun_, cases_) = Rec.retype(fun, rename(_: Type), rename(cases)): @unchecked
        val that = Subst(params -- fun_.params, vars)
        Rec.retype(fun_, that(_: Type), that(cases_))

  // assigned variables can only be renamed
  def lhs(x: Var): Var =
    this(x) match
      case x_ : Var =>
        x_

      case e =>
        Error.raise("cannot substitute assigned variable", x, e)

  @targetName("Subst.lhsVars")
  def lhs(xs: List[Var]): List[Var] =
    for x <- xs
    yield lhs(x)

  def apply(attrs: Attrs): Attrs =
    attrs.map(this(_))

  def apply(prog: Prog): Prog =
    prog match
      case Break | Continue | Return =>
        prog

      case Spec(xs, pre, post) =>
        Spec(lhs(xs), this(pre), this(post))

      case Assign(xs, rhs) =>
        Assign(lhs(xs), this(rhs))

      case Call(proc, args, res, vars) =>
        Call(proc, this(args), lhs(res), lhs(vars))

      case Block(locals, progs, attrs) =>
        val (rename, that) = avoid(locals)
        Block(rename.lhs(locals), that(progs), that(attrs))

      case Choice(progs) =>
        Choice(this(progs))

      case If(test, left, right) =>
        If(this(test), this(left), this(right))

      case While(test, body, attrs) =>
        While(this(test), this(body), this(attrs))

      case Iter(body, attrs) =>
        Iter(this(body), this(attrs))

      // the time is renamed like the bound variables of binders
      case Ode(time, xs, rhs, dom, attrs) =>
        val (rename, that) = avoid(List(time))
        Ode(rename.lhs(time), lhs(xs), that(rhs), that(dom), that(attrs))

      case Par(progs) =>
        Par(this(progs))

  @targetName("Subst.applyParams")
  def apply(params: List[Param]): List[Param | T] =
    for p <- params
    yield this(p)

  @targetName("Subst.applyTypes")
  def apply(types: List[Type]): List[Type] =
    for typ <- types
    yield this(typ)

  @targetName("Subst.applyVars")
  def apply(vars: List[Var]): List[Var | E] =
    for x <- vars
    yield this(x)

  @targetName("Subst.applyExprs")
  def apply(exprs: List[Expr]): List[Expr] =
    for expr <- exprs
    yield this(expr)

  def apply(cs: Case): Case =
    val Case(pat, body, cond) = cs
    val (rename, that) = avoid(pat.free.toList)
    Case(rename(pat), that(body), that(cond))

  @targetName("Subst.applyCases")
  def apply(cases: List[Case]): List[Case] =
    for cs <- cases
    yield this(cs)

  def apply(upd: Upd): Upd =
    val Upd(cond, rhs) = upd
    Upd(this(cond), this(rhs))

  @targetName("Subst.applyUpdates")
  def apply(updates: List[Upd]): List[Upd] =
    for upd <- updates
    yield this(upd)

  @targetName("Subst.applyProgs")
  def apply(progs: List[Prog]): List[Prog] =
    for prog <- progs
    yield this(prog)
