# A new prover on top of the cheap simplifier

Status (Dec 15, 2026): design, nothing implemented. A new variant of `-prove`, written from scratch on top of the
cheap simplifier of the package `simplify` ([simplify.md](simplify.md)), compared against the current `-prove`,
which stays as it is.

## Why

The current `-prove` mixes the cheap simplifier with expensive steps ([doc/prove.md](../doc/prove.md)):

| cheap: the simplifier | expensive: the prover |
|---|---|
| the context (classes, solutions, simplex) | case splits (`Prove.cases`, `Prove.interval`), up to four deep |
| rewriting modulo the classes, matching modulo AC | counterexamples (`Eval.counterexample`) |
| canonical forms of binders (`Canon`) | forward lemmas `{:fw}`, tried at every term of every assumed fact |
| polarity, factoring | views and combinator contexts, memoized |

The new variant keeps them apart: the simplifier is a function, formula in, residual out, with persistent contexts
and no state across rounds. For the prover there are three designs:

1. **Steps on the residual** (below, "The steps" to "Case splits"): each step turns the residual into an equivalent
   formula (or adds a consequence of a fact in scope as an antecedent), which the simplifier then simplifies; a
   waterfall with acceptance, as in ACL2.
2. **A search like DPLL on the residual** ("Alternative: a search like DPLL"): the same steps as decisions, with
   backtracking.
3. **A ground prover fed by the structured facts** ("Alternative: a ground prover"): the structure of the residual
   generates ground clauses (instances of quantified facts, case distinctions), which a prover with persistent state
   decides by the theories, without contextual simplification; the simplifier prepares the structure and presents
   the result.

## The steps

Every step is sound by construction; whether a step is accepted decides only how the residual reads, never its
soundness. The residual is always one formula, so a failed proof needs no printer of its own: it is the best residual
found.

| step | at position p | for |
|---|---|---|
| **case split** on a | φ ↦ `ite(a, φ, φ)`, at the innermost scope that binds the variables of a | `half` (`i mod 2`), `eqn3` |
| **instances** of quantified facts in scope | φ ↦ ψσ₁ ∧ … ∧ ψσₙ ⇒ φ | prelude `:pattern`s, generations beyond one |
| **unfolding** of f(t) | f(t) ↦ body[t], one occurrence | Dafny's fuel, definitions not `:rw` |
| **counterexample** | φ ↦ false if it evaluates false at small values | as `Eval.counterexample` |

`ite` is strict in its test, so each branch of a split is simplified with a or ¬a in its context, and the clauses and
`nary` take the rest apart: a split under a quantifier needs no structure of its own (the open item "case splits
under nested quantifiers" of simplify.md).

## Case splits

**Acceptance: all cases close, or all but one.** A split into the cases g₁ … gₖ (exhaustive) is accepted if every
case closes, or every case but one, gᵢ, whose residual Rᵢ the result is, with its guard as a fact: `gᵢ ⇒ Rᵢ`. The
guard must stay, since Rᵢ was simplified under it; `(a ⇒ φ) ∧ (¬a ⇒ φ)` with the case a closed is `¬a ⇒ R`.
With two cases or more open, the split is dropped.

- **The residual stays one goal**, without case structure, and is more specific than before the split.
- **It localizes a failure**: the residual of a wrong VC names the case in which it fails (`brs1f`: `i$7 == 0 ⇒ …`),
  which brings back the cause that the simplifier loses when it drops a literal decided false (simplify.md,
  "Observations").
- **It subsumes unit propagation and resolution.** A split on a literal L of a ground clause fact whose case L closes
  leaves `¬L ⇒ R`: failed-literal probing. `(¬A ∨ X) ∧ (A ∨ Y)`, the shape left in residuals that factoring does not
  touch, needs a split on A. The backward lookup of ground clauses in the simplifier (below) may then be unnecessary,
  if the prover's steps are cheap enough.
- **Multi-way splits alike**: three of four cases of `x % 4` closed give `x % 4 == 1 ⇒ R`; so the interval of
  `Prove.interval` and disjunctive premises of three.
- **Scope**: the guard is an antecedent at the scope where the split was placed, `∀x. … ¬a(x) ⇒ R` under a binder.
- **Early exit**: a candidate is dropped as soon as two of its cases stay open, before the rest are tried.
- **Choice**: among the candidates, the first accepted in the order of candidates, so the result is deterministic
  (the smallest residual would need all of them tried).
- **Size**: a split closed but one never weakens the goal, but its residual may be larger (the guard, unfolded
  parts); accepted anyway, measured.

**Candidates**, from the residual, cheapest kind first: literals of ground clause facts (propagation), tests of
`ite`, the cases of `Prove.cases` (disjunctive premises, atoms of guards of updates, `x % m` by a literal
`2 <= m <= 4`, on the polynomial without its constant), the interval of `Prove.interval`. Read over write needs no
split, the simplifier makes it an `ite`.

**Budget**: a number of simplifications per goal, not a depth; after an accepted split the candidates of the new
residual are tried, within the budget.

**Each case by the full simplifier, as in ACL2**: a case is the formula at the position of the split with `a` or `¬a`
in its context, simplified by the same simplifier as everything else (theories, rules with their conditions,
forwarding at the atoms), not by a lighter one; that is what makes a split pay. Only the subformula φ at that
position is simplified again: the context at the position is built once and kept (contexts are persistent values),
so a candidate costs two simplifications of φ, not of the whole goal. Unlike ACL2, whose simplifier splits on the
tests of `if` it meets and always commits (each case a goal of its own through the waterfall), a candidate here is
tried and may be dropped; with candidates from the (small) residual, the early exit, and the budget this stays
affordable. How long one simplification of a typical residual takes without the JVM is not measured; counting the
simplifications and candidates per goal (ACSL sample, `dijkstra`) would tell.

## Alternative: a search like DPLL

Instead of the waterfall above, the search as DPLL with chronological backtracking:

- **The trail is the persistent contexts**: a decision is `ctx.assume(a)`, backtracking forgets the context; nothing
  is undone.
- **A failed decision is a fact at its level**: a decision `a` whose subtree closes gives `¬a` one level up. Nested
  decisions are allowed under `a`, which is refuted only if its whole subtree closes (ACL2's nested splits with
  backtracking). "All cases closed but one" is the failed-literal step of DPLL.
- **Propagation is the full simplifier**, at the position of the decision only. It costs a simplification per node,
  not almost nothing as unit propagation in SAT, so the search must stay small and the choice of decisions decides:
  the regime of **lookahead solvers** (march, kcnfs), with few nodes, an expensive lookahead per candidate, and failed
  literals as their main gain. Decisions picked by lookahead: each candidate tried one level deep, the one that
  simplifies most taken.
- **No conflict analysis**: CDCL learns clauses from the reasons of a conflict, which needs provenance, decided
  against in simplify.md (no fine-grained dependencies); so no backjumping and no learned clauses, only the negated
  decision at its level.
- **The residual is not a model**: exhaustive DPLL would leave a tree of open leaves. The search may go deep to refute
  a decision, but only refuted decisions enter the residual (the rule of "Case splits"); at the end of the budget the
  residual is what was accepted up to then.
- **Wrong VCs**: an open branch without candidates left is a scenario; `Eval.counterexample` at its leaf may confirm
  it, and its decisions explain the failure, which the twins should show.
- **The dilemma rule** (Stålmarck), for splits that close nothing: decide `a`, simplify both branches, and keep what
  holds in both as facts of the parent (an equation in the classes of both, a literal decided by both residuals). The
  intersection of the classes is easy, that of two simplex states is not, so it is limited to equations and literals.
  An experiment.

Budget as above, a number of simplifications rather than a depth.

## Alternative: a ground prover fed by the structured facts

The prover works on ground clauses only, with all decision procedures, by the infrastructure of the simplifier
(`Classes` with use lists, the simplex, `Poly`, `Matching` modulo the classes and arithmetic, `Rules`, persistent
contexts as the trail), but without contextual simplification; it keeps state along a branch.

**Why state pays here**: in the simplifier, state across rounds did not pay (`-seqn`): contexts are many and short
(halves, branches, conditions, 888 frames on `max-Impl`), and each was simplified again anyway. A ground prover has
one long-lived context per branch, where use lists, watches, and incremental matching pay, as in SMT solvers. This
is decision 8 of simplify.md: persistent state (clause sets, indices) belongs to the prover.

**The structured facts generate ground clauses**; the prover decides them:

- **Case distinctions from the ground structure**: a ground clause fact is a disjunction to decide, a test of an
  `ite` the atom of a split, a disjunction among the antecedents a clause, and the sources of `Prove.cases` (guards of
  updates, `x % m`, the interval) atoms to decide. The structure says which atoms are worth deciding.
- **Instances of quantified nodes, with their path**: a node `∀x. A₁ ∧ … ⇒ B` under the antecedents P₁ … Pₖ of its
  position gives at a term t the ground clause `¬P₁ ∨ … ∨ ¬Pₖ ∨ ¬A₁σ ∨ … ∨ Bσ` (σ: x ↦ t). The path condition stays
  as literals of the clause, so the instance is sound wherever it is used, without contexts.
- **The two meet**: the instance of a node with several literals or nested quantifiers is a structured fact again,
  whose clauses are new case distinctions; instantiation produces what DPLL decides. Nesting becomes generations of
  instances, not nested contexts.
- **Triggers and relevance**: triggers are matched at the ground terms known to the prover (a set of support); a node
  is taken apart only when one of its literals or a trigger becomes relevant on the branch (relevancy propagation as
  in z3), so that the clauses do not explode up front.

**The loop**, on the negated goal, Skolemized (ground literals and clauses directly, quantified facts and axioms as
sources of instances and rules): propagate (the theories, unit propagation over the ground clauses with watches),
instantiate (matching at the known terms), apply rules, backtrack on a conflict, decide, within a budget.

- **Unit propagation becomes cheap**: the objection that a literal has no event when it changes value (contexts are
  many) does not hold in one long-lived context, whose `assume` reports the watched atoms it decided.
- **Rules as ground equations**: an instance `l = r` of a rule is added to the classes, undecided conditions as a
  clause `¬c ∨ l = r`. Both forms of a term are kept, unlike in the simplifier, which rewrites it away ("rewriting
  destroys terms that later steps need": `LitInt`, fuel; `g1` folded and unfolded side by side). A step towards an
  e-graph, not saturation: rules fire at registered terms only.
- **Integers**: the simplex is rational; completeness on Int needs branches on fractional values or cuts, as
  decisions.
- **Learning** is welcome, but later: without explanations of the theories the backtracking is chronological; proof
  forests of the classes and Farkas coefficients of the simplex would give conflict clauses (see "Resolution").

**The roles**: the simplifier prepares the structure (the residual, its positions, the path conditions) and presents
the result; the prover sees ground clauses and the theories only. A failed proof leaves an open branch, not a
residual, so the residual is the simplifier's: simplify, prove, and on failure simplify again with what the prover
derived at level 0 (failed decisions, unit instances) as antecedents. The open branch is a scenario for wrong VCs,
which `Eval.counterexample` may confirm.

**Costs and doubts**:

- It approaches a small SMT solver, so its value must be what z3 lacks: the conditional rules of the database with
  binders and higher-order patterns (TEQ), polymorphism without monomorphization, rules as written (`pow4_times`,
  `rem`). For plain verification conditions, z3 after the cheap simplifier is hard to beat.
- TEQ: traces, maps, and `invs` are ground terms with inner binders, opaque in the classes and matched by the matcher
  of `-prove` with binders; but views and the bodies of combinators simplified under their invariants are contextual
  simplification, which this design leaves out: they become rules or stay in the simplifier.

| | steps on the residual (waterfall, DPLL) | ground prover |
|---|---|---|
| state | none, the simplifier as a function | persistent along a branch |
| cost per step | a simplification of a subformula | an `assume`, incremental |
| residual | the formula itself | the simplifier's, strengthened by facts of level 0 |
| views and combinators of TEQ | in the simplifier | outside, as rules or a pass of the simplifier |
| closeness to z3 | far | near |

The ground prover is the better engine, the steps on the residual give the better residuals; they combine: the
ground prover refutes, the simplifier presents.

## Resolution

Where resolution has a place, and where not:

- **Not as an engine of its own on ground clauses**: DPLL is tree resolution, CDCL general resolution with learning
  (conflict analysis resolves over the reasons of a conflict). With learning, resolution comes guided by conflicts,
  not by saturation; a saturating resolver next to it would duplicate the search.
- **Not as superposition on the quantified facts** (Vampire, E): the classes and the rules cover the equational part
  on the ground side; saturating quantified facts against each other blows up on verification conditions (preludes,
  matching loops) and gives up the property that everything derived concerns the terms of the problem.
- **Instances where triggers fail**: Inst-Gen (Korovin) and the literal triggers of simplify.md find instances by
  unifying a literal of a quantified fact with a complementary ground literal, not by matching a term: axioms without
  a usable trigger whose variables only literals bind (`pow2_double`, `∀p d. pow2(p) ∧ d = 2·p ⇒ pow2(d)`).
  Unit-resulting resolution between quantified facts and ground facts: instances driven by facts, not by terms.
- **Presenting the residual**, by the steps of SAT preprocessing (SatELite) that only shrink: self-subsuming
  resolution (`(A ∨ X) ∧ (¬A ∨ X ∨ Y)` to `(A ∨ X) ∧ (X ∨ Y)`, the resolvent replacing the clause it subsumes),
  subsumption of clauses (the ground form of the subsumption of quantified facts proposed below), and the bounded
  elimination of an atom that occurs in few clauses (`(¬A ∨ X) ∧ (A ∨ Y)` to `X ∨ Y` where A occurs nowhere else),
  the shape that factoring missed; it removes auxiliary atoms of cases from the output. Cheap, local, never larger:
  they belong to the simplifier or its last pass rather than to the prover.
- **Learning, later**: conflict analysis as resolution over reasons, once the theories explain (proof forests,
  Farkas coefficients).

## Forwarding

Today every `{:fw}` trigger is tried at every term of every assumed fact, instances are one generation, simplified
again at every firing (a memo cost more), and the database is written around that cost (doc/teq.md, "What a forward
lemma costs"): triggers on folds, one fact per lemma, no variables bound by conditions alone. The database has 18
forward lemmas (`arithmetic` 7, `series` 5, `aggregation` 3, `search` 2, `sorted` 1). The cheap simplifier forwards
at the atom (`Context.at`), from the quantified facts of the goal only.

Split by where an instance is needed:

- **Database `{:fw}` lemmas in the simplifier**, matched at the terms of each atom in the context of its position
  (`Context.at`), indexed by the head of their trigger: their triggers are folds with distinct heads, so the cost is
  the atoms times the lemmas of that head, mostly none. They are needed where only their term occurs, in nested
  contexts as well as at the top.
- **Instances beyond one generation, and the `:pattern` axioms of preludes, as a prover step**: one step adds all
  instances at the terms of the residual (a set of support: not at terms only the prelude mentions) as antecedents
  written into the formula, and the simplifier drops those that do not help. Written into the formula and not passed
  as hidden facts: otherwise the residual could rely on an instance whose quantified source the simplifier removed
  (self-justification, simplify.md). The cost: residuals may carry instances left over. The cheap simplifier no
  longer makes the instances of prelude axioms by `:pattern`, so the Dafny queries (`max-CheckWellFormed`, `sum`)
  are not closed by it alone.

Open: whether a database lemma with variables bound by its conditions stays `{:fw}` or becomes a rule with binding
conditions, which the cheap simplifier supports.

## Support for trace equation systems

What `-prove` provides for `-teq` ([doc/prove.md](../doc/prove.md), [doc/teq.md](../doc/teq.md)):

1. **Matching**: higher-order patterns (Miller's fragment), the binders of `Trace`, `Maps`, `Invs`, updates matched
   case by case with maps synthesized, guards `D(x, h) && φ`, alternatives (the definitions of a variable, the
   structural view, the projected view), dependencies of the per-variable form.
2. **Combinators in the simplifier**: unreachable bodies (`stop(init)`, `nil`), cases rather than conditionals,
   choices lifted by polarity, remainders and `wrapped`, bodies simplified under their invariants.
3. **Views** of cycles, memoized by the keys of `Canon`.
4. **Rule policy**: rules in the order of the file, which decides the abstraction of a fragment; a bound on the steps;
   definitions unfolded only if `:rw` (`counter` and `consts` stay folded).
5. **`Slice`**: programs and `-slice`.

Conflicts with the cheap simplifier: it unfolds the definitions that are not recursive eagerly, which breaks the
database (and `hard2`, `geo1`: `rem` unfolded before `pow2_even` matches); unfolding must follow `:rw`. Its matcher
is modulo the classes and arithmetic, without binders; TEQ needs the layer of binders and higher-order patterns on
top of it, one matcher extended.

Staging (open):

- **(a) Flat first**: the prover for verification conditions without combinators, compared on the ACSL sample, the
  twins, the Dafny patterns, and SMT-LIB; TEQ as a second stage, a theory of combinators (items 1–4) in the new
  simplifier. Constraints fixed in advance so that the first stage need not be redone: rules in the order of the
  file, unfolding by `:rw`, a matcher interface that takes binders. `Slice` stays with the current engine.
- **(b) TEQ from the start**: the matcher and the rule policy designed for binders now, the theory of combinators
  second.

Preferred: (a) with the constraints of (b).

## From the work on the cheap simplifier (Dec 15, 2026)

Points not written in simplify.md that the design relies on:

- **Polarity in dead positions**: in an inconsistent context a formula takes the value that closes the goal (true at
  positive and neutral positions, false at negative ones). For n-ary connectives this is the neutral element in two
  of four cases (a dead conjunct of a goal, a dead disjunct of an antecedent: the part is removed) and the absorbing
  one in the other two (a dead disjunct of a goal, a dead conjunct of an antecedent: the whole closes), exactly where
  that is correct; refuting disjuncts to clean them up is never better. Neutral: the test of an `ite`, the sides of
  equations and equivalences, arguments of functions, values of binding conditions; the branches of an `ite` that is
  a formula keep the polarity; conditions of rules are positive.
- **Unit propagation in the simplifier** (an alternative to propagation by splits): a literal's value is a theory
  query and there is no event when it changes, so propagation to a fixpoint costs queries per context or needs
  watches (what made `-seqn` expensive). Proposed instead: backward use when a literal is decided, after the theories
  and before refutation: L holds if a ground clause fact `R₁ ∨ … ∨ Rₙ ∨ L'` has L' implying L and every Rᵢ denied,
  recursively under a guard against cycles, like conditions of rules. Literals identified by their theory atom:
  arithmetic by the linear form without constant up to sign (`k < tmp` denies `k == tmp`), other equations by the
  unordered pair of roots, atoms by the application over roots; keys as assumed, no renormalization (a merge in
  between makes the lookup miss: incomplete, sound). No memos. Open: candidates per decision times decisions;
  counters not run. Would help `dijkstra`, `brs1f`, `partial_mod_count`.
- **Factoring is not resolution**: `(A ∨ B) ∧ (A ∨ C)` to `A ∨ (B ∧ C)` changed none of eleven residuals; the shape
  in residuals is `(¬A ∨ X) ∧ (A ∨ Y)` (see "Case splits").
- **Lookup of quantified facts** misses whenever binders were renamed apart, i.e. always: alpha-normal lookup
  (bound variables named by position) would make it fire; subsumption (an instance of a hypothesis clause whose
  literals are among those of the goal clause, matched modulo the classes) is stronger, a candidate prover step. The
  simplifier keeps plain lookup for now.
- **Measurements of `-simplify`**: Dafny queries (`max-Impl`, `max-CheckWellFormed`, `init`, `wrong`, `sum`)
  1.1–1.9 s each, output 15–35 % smaller, none closed (they need prelude instances by `:pattern`); 20 satisfiable
  SMT-LIB instances: 18 stay sat under z3, one timeout at 10 s, several outputs up to 30 % larger from read over write
  as `ite`.

## Comparison

The new variant behind a flag of its own, the current `-prove` unchanged. Measured: goals closed, size of the
residuals, time (one run at a time, repeated, the minimum; every experiment approved first). Inputs: the ACSL sample
(20 tasks), the twins (soundness: no wrong VC closed, the residual mentions the mutation), the Dafny patterns,
SMT-LIB instances; in the second stage `examples/dafny/teq`, `examples/c/teq` (`CUVEE_TEQ=1`) and the benchmark
definitions of SV-COMP.

## Open

- Staging of TEQ, (a) or (b).
- The design: steps on the residual (the waterfall with acceptance, or the search like DPLL), or the ground prover
  fed by the structured facts, with the simplifier presenting its result.
- For the ground prover: how the contextual parts of TEQ (views, bodies of combinators) fit; explanations of the
  theories for learning; whether a prover this close to z3 is worth building, against closing the gaps (rules, TEQ)
  in front of z3.
- The name of the flag and the package.
- Whether the simplifier stops unfolding definitions that are not `:rw`, leaving unfolding to the prover (fixes
  `hard2`, `geo1`; may cost goals the simplifier closes now).
- Unit propagation as splits in the prover or as backward lookup in the simplifier: counters on the candidates first.
- Instances left over in residuals: whether to remove the antecedents that no literal of the result depends on.
