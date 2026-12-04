package cuvee.prove

import cuvee.Error
import cuvee.sexpr
import cuvee.core._

// a conditional rewrite rule lhs = rhs if cond, whose variables vars may be instantiated by arbitrary expressions
// of the same type, and whose type parameters may be instantiated by arbitrary types;
// variables that occur only in the condition are instantiated by matching it against the facts of the context
// (see Rewrite.conditions);
// the other free variables are constants, e.g. those of the facts of the context (see Context.assume);
// the attributes are those of the command of the rule, whose :named identifies it (see Rules.from and Context.applied)
case class Rule(params: Set[Param], vars: Set[Var], lhs: Expr, rhs: Expr, cond: Expr, attrs: Attrs = Attrs.empty):
  def removeAs =
    copy(lhs = lhs.removeAs)

  // the name of the lemma or the function of the rule, none for the rules of the facts of a context
  // its :named, otherwise the :qid of its quantifier (see smtlib.Parser.assertion)
  def name: Option[String] =
    (attrs.values[sexpr.Id]("named") ++ attrs.values[sexpr.Id]("qid")).map(_.text).headOption

object Rule:
  // whether the condition of a rule has no invs among its conjuncts, which would be matched against the invs facts of
  // the context (see Rewrite.conditions and Simplify.iterations)
  def plain(rule: Rule): Boolean =
    !And.flatten(rule.cond).exists(_.isInstanceOf[Invs])

  // well-formedness of rules from the input, see Rules.from
  def check(rule: Rule): Rule =
    val Rule(params, vars, lhs, rhs, cond, _) = rule

    Error.report("variables of right hand side do not occur in left hand side or condition", rule):
      require((rhs.free intersect vars) subsetOf (lhs.free ++ cond.free))

    Error.report("left hand side of rule is a variable", rule):
      require(!lhs.isInstanceOf[Var])

    Error.report("sides of rule have different types", rule):
      require(lhs.typ == rhs.typ)

    rule

  // the rule of a formula: the universally quantified variables are the variables of the rule,
  // the premise of an implication is its condition, and the conclusion must be an equation l = r,
  // an equivalence l <=> r, a negation not φ (φ = false), or a boolean atom φ (φ = true)
  // `vars` are the universally quantified variables so far, the variables of the rule,
  // and `cond` the conjunction of the premises so far, the condition of the rule
  def from(params: Set[Param], vars: Set[Var], cond: Expr, phi: Expr): Rule =
    phi match
      case All(bound, body) =>
        from(params, vars ++ bound, cond, body)

      case Imp(cond_, body) =>
        from(params, vars, if cond == True then cond_ else And(cond, cond_), body)

      case Eq(lhs, rhs) =>
        Rule(params, vars, lhs, rhs, cond)

      case Eqv(lhs, rhs) =>
        Rule(params, vars, lhs, rhs, cond)

      case Not(atom) =>
        Rule(params, vars, atom, False, cond)

      case App(fun, _, _, _) if !connectives.contains(fun.name.name) =>
        Rule(params, vars, phi, True, cond)

      case _ =>
        Error.raise("rewrite rule is not an equation, an equivalence, a negation, or a boolean atom", phi)

  // the premises of a formula ∀ xs. φ ==> ψ, as in from: the universally quantified variables so far `vars`, those of
  // the formula, the conjunction of the premises so far `cond`, that of φ, and the conclusion ψ
  def premises(vars: Set[Var], cond: Expr, phi: Expr): (Set[Var], Expr, Expr) =
    phi match
      case All(bound, body) =>
        premises(vars ++ bound, cond, body)

      case Imp(cond_, body) =>
        premises(vars, if cond == True then cond_ else And(cond, cond_), body)

      // the annotations of nested quantifiers, e.g. their own patterns in the preludes of Dafny, are skipped
      case Note(body, _) =>
        premises(vars, cond, body)

      case _ =>
        (vars, cond, phi)

  // the patterns of an axiom, the terms of each of its attributes :pattern (see smtlib.Parser.assertion)
  def patterns(attrs: Attrs): List[List[Expr]] =
    for terms <- attrs.values[List[?]]("pattern")
    yield terms.collect { case term: Expr => term }

  // whether `inner` is a subexpression of `expr`
  def occurs(inner: Expr, expr: Expr): Boolean =
    var found = inner == expr
    expr.map { arg => found ||= occurs(inner, arg); arg }
    found

  // the parts of an axiom ∀ xs. φ ==> ψ₁ && ... && ψₙ whose patterns take the place of :rw and :fw, e.g. those of the
  // preludes of Dafny and Boogie, whose termination is trusted: a conjunct ψᵢ is a rule if it is an equation or an
  // equivalence one of whose sides contains all terms of a pattern, which is its left-hand side, or if a pattern is
  // the atom p of ψᵢ = p or ψᵢ = !p, and the variables of the other side occur in the left-hand side or the premises;
  // otherwise ψᵢ is a forward lemma whose trigger is the first term of the first pattern, the other terms of which are
  // usually premises, whose variables are bound by matching them against the facts (see Rewrite.conditions)
  def patterned(params: Set[Param], phi: Expr, attrs: Attrs): List[Either[Rule, Forward]] =
    val pats = patterns(attrs)
    val (vars, cond, concl) = premises(Set(), True, phi)

    for psi <- And.flatten(concl)
    yield
      // the candidates for the left- and right-hand side, and whether a pattern must be the left-hand side itself
      val sides =
        psi match
          case Eq(lhs, rhs)                                                => List((lhs, rhs, false), (rhs, lhs, false))
          case Eqv(lhs, rhs)                                               => List((lhs, rhs, false), (rhs, lhs, false))
          case Not(atom)                                                   => List((atom, False, true))
          case App(fun, _, _, _) if !connectives.contains(fun.name.name) => List((psi, True, true))
          case _                                                           => Nil

      val oriented =
        for
          terms <- pats
          (lhs, rhs, exact) <- sides
          if (if exact then terms == List(lhs) else terms.forall(occurs(_, lhs)))
          if !lhs.isInstanceOf[Var] && (rhs.free intersect vars).subsetOf(lhs.free ++ cond.free)
        yield Rule(params, vars, lhs, rhs, cond, attrs)

      oriented.headOption match
        case Some(rule) =>
          Left(rule)

        case None =>
          val trigger = pats.head.head
          Error.report("forward lemma whose pattern does not bind its variables", psi):
            require(((psi.free intersect vars) -- trigger.free).subsetOf(cond.free))
          Right(Forward(params, vars, trigger, psi, cond, attrs))

  // the rules of a function definition whose body is a match on one of the formal parameters, one for each case,
  // where the pattern replaces the parameter in the left-hand side, and pattern variables that shadow
  // other parameters are renamed apart; overlapping patterns are not treated specially,
  // although the cases of a match apply in sequence;
  // other definitions are unfolded by a single rule, which terminates for definitions that are not recursive
  def from(state: State, fun: Fun, body: Expr): List[Rule] =
    // the body refers to the formal parameters with the defined sorts expanded (see Type.expand)
    val formals = Type.expand(state, fun.formals)
    val params = fun.params.toSet

    body match
      case Match(x: Var, cases) if formals.contains(x) =>
        for Case(pat, rhs, cond) <- cases
        yield
          val index = formals.indexOf(x)
          val bound = pat.free
          val (formals_, re) = Subst.rename(formals, bound)
          val vars_ = formals_.toSet

          val args = formals_.patch(index, List(pat), 1)
          Rule(params, vars_ ++ pat.free, App(state, fun, args), rhs, cond)

      // a match on a tuple of distinct formal parameters, match (x, y), whose patterns are tuples of patterns,
      // whose components replace the parameters in the left-hand side
      case Match(Tuples(xs), cases)
          if xs.forall(formals.contains) && xs.distinct == xs
            && cases.forall { case Case(Tuples(pats), _, _) => pats.length == xs.length; case _ => false } =>
        for Case(pat, rhs, cond) <- cases
        yield
          val Tuples(pats) = pat: @unchecked
          val (formals_, re) = Subst.rename(formals, pat.free)
          val args =
            for (x, x_) <- formals zip formals_
            yield xs.indexOf(x) match
              case -1 => x_
              case i  => pats(i)
          Rule(params, formals_.toSet ++ pat.free, App(state, fun, args), rhs, cond)

      case _ =>
        List(Rule(params, formals.toSet, App(state, fun, formals), body, True))

  // the rule of a definition with :fold, the converse of the unfolding rule: the body is replaced by a call of the
  // function, which needs all formal parameters in the body (see check), e.g. the traces of teq.dfy, whose
  // trace combinators become the functions that they define
  def fold(state: State, fun: Fun, body: Expr): Rule =
    val formals = Type.expand(state, fun.formals)
    Rule(fun.params.toSet, formals.toSet, body, App(state, fun, formals), True)

  // the logical connectives, which are not boolean atoms
  val connectives = Set("and", "or", "=>", "<=>", "not", "ite", "true", "false")

object Rules:
  // the rewrite rules of the assertions, lemmas, and function definitions with the attribute :rw,
  // and the folding rules of function definitions with the attribute :fold, in the order of the commands,
  // which is the order in which they are tried
  def from(state: State, cmds: List[Cmd]): List[Rule] =
    for
      cmd <- cmds if cmd.isRule
      rule <- from(state, cmd)
    // type annotations e as T are dropped from the left-hand sides of rules, they are needed for typing only,
    // and matching would compare their types literally, which may contain the type parameters of the rule
    yield Rule.check(rule.removeAs)

  // the rules carry the attributes of their command, definitions also the name of their function as :named
  def from(state: State, cmd: Cmd): List[Rule] =
    cmd match
      case Assert(_, params, phi, attrs) if !attrs.contains("rw") =>
        Rule.patterned(params.toSet, phi, attrs).collect { case Left(rule) => rule }

      case Assert(_, params, phi, attrs) =>
        List(Rule.from(params.toSet, Set(), True, phi).copy(attrs = attrs))

      // a definition is either unfolded or folded, both would loop
      case DefineFun(fun, body, attrs) if attrs.contains("fold") =>
        Error.report("definition with both :rw and :fold", fun.name.subscripted):
          require(!attrs.contains("rw"))
        List(Rule.fold(state, fun, body).copy(attrs = named(fun, attrs)))

      case DefineFun(fun, body, attrs) =>
        Rule.from(state, fun, body).map(_.copy(attrs = named(fun, attrs)))

      case _ =>
        Nil

  def named(fun: Fun, attrs: Attrs): Attrs =
    if attrs.contains("named") then attrs else Attrs(attrs.attrs :+ ("named" -> Some(sexpr.Id(fun.name.subscripted))))
