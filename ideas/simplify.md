# A new simplifier: sequents whose theory states persist, so that costly steps are not repeated

Status (Dec 15, 2026): two generations on the branch `simplify`; a third, cheap simplifier from the
designs of `-simplify` and `-prove` with a prover on top is being built in the package `simplify`, replacing both
(see "Decisions (Dec 15, 2026)" and "Plan: the cheap simplifier"); `-seqn` is removed.

- **First generation** (package `simplify`, `-simplify`, tag `simplify-closure`): formulas in clause normal form,
  rebuilt contexts in every round, peephole rules as rewrite rules modulo the classes, a cheap and an expensive
  phase, case splits, instances of quantified facts closed in the context. Results in `notes/` (not tracked) and below.
- **Second generation** (package `simplify.seqn`, `-seqn`): the design of this document. Implemented: frames with one
  theory state each (`Frame`, `Theories`), units printed back from the theories, nodes simplified in rounds, rules and
  instances (`Rule`, `Instances`), axioms as written (see "Plan: axioms as written"), incremental updates of the
  theories (use lists, watches). Not implemented: the two layers, nodes redone only by deltas. Tried and removed: the
  check at the output (see "Self-justification"), the chain and the halves (see "Earlier designs").

The goal of both: **human-readable residual proof goals**, the canonical and sound summary of what is left. The second
generation adds: a structure that keeps what it has derived, so that more costly steps (instances, rewriting into the
classes, case splits, side conditions) pay, since they are not repeated.

## Lessons from the first generation

- **What worked**: each literal simplified in the context of the others, by halves (`nary`, each literal enters log n
  contexts); one order for every choice (`Order`: the variable solved for, roots, ordered rules), which made the
  rounds terminate; rewrite rules matched modulo the classes; side conditions checked at a depth, not recorded; the
  phases; on 20 ACSL tasks 14 closed against 7 of `-prove`.
- **Everything is recomputed every round**: contexts are rebuilt from the formula, instances matched and normalized
  again, also for parts that did not change; most instances found are implied (50–80 %), most of the rest the same as
  in the round before.
- **Rewriting destroys terms that later steps need**: a goal written over the roots of its classes loses `LitInt(2)`
  and the fuel `$LS(...)` of Dafny's functions, at which the patterns of the prelude match; the definitions never fire
  again. An e-graph keeps all terms.
- **Instances only at the terms of the formula simplified** miss facts whose trigger is in another fact (`$Is(a, ...)`
  in `max`, so `a != null` was never known); closing the context under instances needs to decide their premises, which
  by lookup grew into a weaker second simplifier.
- **Dropping unconstrained constants** is sound only at the end of the input: a stage flushes at each `check-sat`, and
  later commands (Boogie's assertions after a sat answer) may mention them.

## Lessons from the second generation

- **Self-justification is not checked, it is avoided**: a check of the output against the input rejected every
  elimination of a variable; instead everything learned is a fact, and what remains of self-justification only
  weakens the output (see "Self-justification").
- **The direction of a rule comes from the rule**: rules oriented by the order of the classes looped (`h[o] = h[o]`),
  folded definitions (`geo1`), and a rule used also through its instances fought the classes (`int_2_U`). Axioms are
  taken as written and never simplified; a quantified equation is a rule or a source of instances, never both;
  equations in goals are relations, forward rules (see "Rules").
- **Conditions must be able to bind variables**: axioms like `pow2(p) ∧ d = 2·p ⇒ pow2(d)` are rules only if `p` is
  bound by matching `2·p` against the term of `d`; the trace equations need the same (see "Steps").
- **Nesting multiplies the cost of every scan**: the goal of `max-Impl` is 888 frames, each inheriting the state of
  its parents; operations that visit the whole inherited state (congruence, matching after merges, pending
  instances) must be indexed by what an addition touches. With that, the cost is a fixed price per frame (about 3 ms),
  the price of the structure; the first generation takes 0.1 s.
- **Subterms stop at binders**: the triggers of a node must be found in its body without its binder, or comparisons
  become its triggers.

## Decisions (Dec 15, 2026)

The purpose: narrow down verification conditions that are not fully correct to a readable residual, fast, always, by
design and not by limits.

### Measurements (0.54.6, 10 s and 2 GB per task, one task at a time)

On the 20 ACSL tasks of the sample, all correct, so every residual goal is incompleteness; goals closed of the goals
of `-vcgen -split`:

| | tasks closed | goals left on the tasks that finished | time per task | killed |
|---|---|---|---|---|
| `-split -prove` | 6 of 20 | 52 on 16 | 0.9–9.5 s | 4 (`partial_mod_count`, `sumt6`, `lcm1`, `dijkstra`) |
| `-split -simplify` | 13 of 20 | 28 on 19 | 1.2–8.1 s | 1 (`dijkstra`) |
| `-split -seqn` | 15 of 20 | 24 on 19 | 0.9–2.7 s, `partial_mod_count` 6.5 s | 1 (`dijkstra`) |

About 0.9 s of each time is the start of the JVM. `-prove` lacks single instances of quantified array invariants
(`forall t. 0 <= t < N ==> a[t] == 1` at a given `t`), on which the array tasks depend; the nonlinear tasks (`lcm1`,
`geo1`, `hard2`, `lcm2`) are about equal under all three, they need nonlinear reasoning, not structure.

**A wrong VC**: `brs1f.c` (array-fpi, expected false) with the annotations of its true twin `brs1.c` transplanted
(only change `sum[0] = N/2 + 10;` instead of `sum[0] = 0;`): `-split -seqn` (2.3 s) leaves two goals, the error as the
literal `(<= (div N$6 2) (- 10))` and the valid `(<= (- 10) (div N$6 2))` under `0 < N$6`; `-split -prove` (5.9 s)
leaves seven, five valid ones that need one instance of a quantified premise, and the error as `(not (and ... (< 0
N$6)))`: the conclusion was decided false, the premises remain, what fails is gone.

**`dijkstra`** (`nla-digbench-scaling/dijkstra-u_valuebound100`, without `-split`): `-prove` spends its time in
polynomial normalization (409,379, of which 373,091 in the classes, in its first round); `-simplify` finishes the
main goal in 4.9 s, open; `-seqn` does not finish in 10 s. Stack samples of `-seqn`: every one in instance work,
`Instances.retry` from `Theories.assume`, deciding literals of pending instances by checks of the simplex, and
`Instances.made`, hashing nested sequents. Causes:

- every `ite` in a term opened both branches as contexts, also with a decided test (`quot` of the C prelude is an
  `ite` on the sign); fixed: `ite` is strict in its test (`Simplifier.once`), retries 1,029 to 253, still not finished;
- `Theories.assume` matches and retries eagerly, but only `settle` consumes the instances, which frames call and
  the contexts of branches and conditions do not: their instance work is thrown away;
- the axioms of `Pow4` give no rules: `pow4_times` and `pow4_quarter` (conclusions that do not bind all variables)
  are neither rules nor forward rules, `pow4_pos` and `pow4_div` (a comparison and an arithmetic equation) are forward
  rules with the trigger `pow4(q)`; the node of the goal for the first loop (which assigns only `q`) has the literal
  `pow4(q)` binding all its variables, so the rest of the goal is a forward rule, whose instances are copies of the
  goal with its cubic invariants, pending and retried.

### The design of the cheap simplifier

Built from the designs of `-simplify` and `-prove`, not from the frames of `-seqn`:

1. **The simplifier is the cheap round only**; no instances by generations, no case splits, no depth. A **prover on
   top** of it does the search (instances, case splits, superposition or saturation), with the simplifier in the role
   of forward simplification (Vampire, E).
2. **Conditions of rules are decided by the same cheap simplifier**, not by lookup; a guard against cycles (the same
   rule at the same term while its condition is open) instead of a depth.
3. **Rules from axioms and definitions are oriented exactly as written**; rules picked up from goals are not bound to
   that.
4. **A quantified fact is a rewrite rule or a forward rule, never both** (today an atom is both, which lets an
   instance justify the node it came from).
5. **Conditions may bind variables**, in the order as written: a condition `l = r` simplifies its bound side and
   matches the other against its class, which includes evaluation (`x = s` binds `x`); both sides with unbound
   variables is no valid mode. With this, `pow4_times` is the rule `pow4(d) → true if d == 4*q, pow4(q)`.
6. **One matcher** for rules, binding conditions and triggers: modulo the classes and modulo arithmetic as in
   `-prove` (sums and products modulo associativity and commutativity, constants cancelled within the sign of the
   term, the neutral 1, comparisons by difference and `<`/`<=` on Int), no division (`2*p` does not match `6`), only
   at the operators of arithmetic. Then `pow4_pos` and `pow4_div` are rules, too.
7. **`ite` is strict in its test** (done in `-seqn`).
8. **Persistence**: persistent data structures (a context on top of another without copying, dropped by forgetting
   it) are kept, every branch and condition is such a context. State across rounds (frames kept, use lists, watches,
   pending instances) is dropped: the costly steps it was to save leave the simplifier, nodes were simplified again in
   every round anyway, and no measurement shows a payoff (`max-Impl` 2.35–3.9 s against 0.1 s of the first
   generation, with different outputs; reuse of contexts saved 5–15 % on Dec 9). The simplifier is a function,
   sequent in, residual out; persistent state (clause sets, indices) belongs to the prover. No ablation was made;
   whether rounds rebuilt from scratch stay cheap on deep nesting (`max-Impl`) is to be watched.

What made `-seqn` expensive on `dijkstra` were the instances; whether they dominate in general, or the frames and
printing per round, was not profiled (`max-Impl`, `partial_mod_count`).

### Benchmarks

- **The ACSL sample** (20 correct tasks): completeness and speed, a baseline.
- **Twins**: 230 tasks expected false in `benchmarks/acsl` whose code differs from an annotated true task of the same
  folder by at most 8 lines (the file name in `reach_error` is 2 of them); the annotations of the true task
  transplanted into the false program (a script that aligns the code lines and keeps the annotations before the line
  they precede; all 230 reproduce the code of the false task exactly). Wrong VCs with a known cause: a simplifier
  must not close one (soundness), should leave few valid goals, and its residual should mention the mutated term.
  Which of them are wrong, not unknown, was not checked.
- **Weakened annotations** of the true tasks (an invariant dropped, a bound weakened, by the tables of the
  generator): the residual should be the missing inductive fact.
- **Scaling**: `dijkstra` (256 goals with `-split`), `max-Impl`.

### Open

- The interface of the prover: the printed residual or the theory states.
- The residual of a failed proof: the simplifier's, or with what the prover derived?
- Nonlinear arithmetic, which neither superposition nor the simplifier covers.
- Definitions left closed until their body becomes relevant (Dafny's fuel); for now they are unfolded eagerly.

## Plan: the cheap simplifier (Dec 15, 2026)

The goal is not to close as many goals as possible, but a simplifier that is smooth, quick, and reasonably useful:
its residual is what a reader looks at. `-seqn` and the package `simplify.seqn` are removed; the cheap simplifier
replaces the first generation in the package `simplify` behind `-simplify`, whose traversal it keeps (terms
bottom-up in context, each literal of a clause in the context of the others by halves, `nary`), with the following
changes. Code of `-prove` and `simplify.seqn` is copied where needed, never shared.

**Rounds at the top.** A round simplifies the whole formula once in a context built from it; rounds repeat until the
formula does not change (a bound on the rounds as a guard only). Nothing persists across rounds: each round rebuilds
its contexts, which are persistent values (a context on top of another without copying, dropped by forgetting it),
so that what a round could not decide is tried again in the next one for free.

**The context**: classes with congruence, the simplex, the solutions of equations of arithmetic, atomic facts and
other (quantified) facts by lookup, and rewrite rules; instances of a restricted kind (below). No pending instances,
no watches, no generations beyond one.

**One phase**, no depth, no case splits: the expensive phase and the splits of the first generation are removed,
they are the business of a prover on top.

**Rules**:

- *global*: the peephole rules of the theories and the definitions of the functions that are not recursive
  (`Rules(state)`), unfolded eagerly;
- *axioms*, the quantified assertions of the problem, **as written**: `∀xs. c₁ ∧ … ∧ cₙ ⇒ lhs = rhs` is the rule
  `lhs → rhs` if all of `cᵢ`, an atom (a comparison included) `lhs → true`, a negated atom `lhs → false`, where
  `lhs` is an application; axioms are not simplified and stay in the output as they are; an axiom that is no rule
  is a quantified fact for lookup;
- *local*, from the quantified facts of the goal in the context: a fact whose conclusion is an atom other than an
  equation or comparison that binds all its variables is the rule `atom → true` (`→ false` if negated) with its
  other literals as conditions; it is not used inside its own literal, which the halves ensure (a literal is
  simplified in the context of the others only).

A quantified fact gives a rule or instances, never both.

**Conditions** are decided by the same simplifier, simplified to `true`, in the order as written; a condition may
**bind** variables that the left-hand side does not: a condition `l = r` with unbound variables on one side
simplifies the bound side and matches the other side against the members of its class (which includes evaluation,
`x = s` binds `x`), an atom with unbound variables matches the atoms that hold in the context; a rule whose
variables are not bound in this order is no rule. Against cycles, a rule is not tried at a term while its
conditions at that term are being decided (the guard `active` of `-prove`), instead of a depth.

**The matcher** (rules, binding conditions, triggers): modulo the classes, a variable binds a term or matches its
class, an application matches the members of the class that apply its function; and modulo arithmetic as in
`-prove`, at the operators of arithmetic only: sums summand by summand modulo associativity and commutativity, one
summand that is a variable taking the rest, constants cancelled only within the sign of the term; products factor by
factor modulo associativity and commutativity; comparisons as the difference of their sides, `<` as `<=` on Int; no
division (`2*p` does not match `6`).

**Instances**: only of the quantified facts of the goal whose conclusion is an equation or a comparison, e.g. the
array invariant `∀t. 0 <= t < i ==> a[t] == 6*(t+1)`, which are relations and not oriented: an instance merges two
classes or adds a bound. Triggers as in the first generation (the least applications that bind all variables, no
arithmetic or formula), matched at the terms of the goal only, not at terms of instances (one generation by
construction); the conditions of an instance are decided by the theories of the context at once, an instance whose
conditions do not hold is dropped, not kept pending (the next round tries again). Nodes of the goal with alternatives
or nested quantifiers and axioms that are no rules give no instances.

**The order** of the classes (roots), of solutions, and of equations ranks terms by the theory that can still work on
them, then by size, then by `Order`: literals 0, variables and constants 1, arithmetic without `div`/`mod` 2,
arithmetic with `div` or `mod` 3, other applications (`select`, `store`, data types, uninterpreted functions) 4; the
rank of a term is the greatest of its own and its subterms', so that a root contains no other member of its class.
Arithmetic is fully understood by the theories, `div`/`mod` by literals partly (multiples of the modulus, common
divisors, bounds of remainders), array reads not at all.

**Terms**: `ite` strict in its test; `div` and `mod` by literals normalized on the polynomial (common divisors,
multiples of the modulus), not by rules.

**Checks**, a few tasks at a time, 10 s and 2 GB each, without `-split`: `brs1f` with the annotations of `brs1`,
`eqn3`, `half`, `zero_sum_const4`, `dijkstra`; the measure is the time and the residual, not the number of goals
closed.

### Implemented (Dec 15, 2026)

As planned, with these refinements, found on the checks:

- **Instances at the atom** (`Context.at`): the forward rules are matched at the terms of each atom in the context
  of its position, where its antecedents are facts; matched only where a term first occurs (at the top of a round),
  an instance whose conditions the inner antecedents decide was dropped and never made again (`brs1f`, `a[i$7] = 1`
  under `i$7 < i$3`). Cost: the terms of the atom times the forward rules, no pending instances.
- **Read over write as a conditional** (`select-store-ite`, after the rules for an index decided equal or different):
  `select(store(a, j, v), i)` is `ite(i == j, v, a[i])`; removed again, since it is a case split (see "No case splits,
  also not local ones").
- **A disequation with a bound** (`Context.strict`): `t < i` on Int by `t <= i` and `t != i` among the literals.
- **Bounds of `div` by a literal** for the simplex: `n * (a div n) <= a <= n * (a div n) + n - 1`.
- **Anchored left-hand sides** (`Rule.anchored`): a comparison is a left-hand side only if a factor of the difference of
  its sides is an application; `pow4_pos`, `q >= 1 → true if pow4(q)`, matched every comparison (a variable summand
  takes the rest) and asked `pow4` of each, 14,500 condition evaluations on `dijkstra`.
- **Bound values are done** (`Simplify.done`): the values bound to the variables of a rule are arguments of the term it
  matched, simplified already, and its conditions take them as they are; otherwise each nested condition simplifies
  them again, exponential in the nesting, e.g. the remainders by 2^32 of C, each with the conditions of `mod-range`
  (87,585 condition evaluations on `dijkstra`, 4,682 after).

Results (0.54.7 plus the changes, 10 s and 2 GB, JVM included):

| task | time | goals left | residual |
|---|---|---|---|
| `brs1f` (wrong) | 1.2 s | 1 | 374 characters, the step of the second loop at `i$7 == 0` |
| `eqn3` | 1.3 s | 0 | |
| `half` | 1.0 s | 1 | 265 characters, needs a case split on `i mod 2` |
| `zero_sum_const4` | 1.4 s | 0 | |
| `dijkstra` | 4.0 s | 1 | 15,956 characters, the cubic invariants modulo 2^32 |

Before: `-seqn` 2.3 s for `brs1f` with `-split`, `dijkstra` killed at 10 s by all three simplifiers.

Observations:

- A literal decided false disappears from its disjunction, which is right, but the cause goes with it: in `brs1f` the
  bounds of `div` decide `div(N, 2) <= -10` false, and what remains is `i$7 != 0`, the case in which it fails.
- A ground implication among the antecedents (`0 < i$7 ==> 0 <= sum[0]`) is used by lookup only, not when its premise
  follows from a disequation and a bound; the residual of `brs1f` keeps `-1 <= sum[0]`.
- Eager unfolding of definitions defeats axioms as written over the defined function: `pow4_div` is the rule
  `rem(q, 4) → 0`, but `rem` is unfolded into a conditional over `mod` before it could match.
- Two bounds that meet are printed as two comparisons (`i$3 <= N$6`, `N$6 <= i$3`), not as an equation.

**Strictness** of the connectives as of `ite`: an inconsistent context, a dead position, decides a formula as true
and leaves a term as it is, without traversing it; a first half of `nary` that contains the absorbing value (false in
a conjunction, true in a disjunction) decides the whole, and an antecedent that is false the implication. Same
residuals and times on the five checks.

**Polarity**: the simplifier carries the polarity of the position, positive in goals and in the conditions of rules,
flipped by a negation and in the antecedent of an implication, kept by the branches of a conditional that is a formula
(monotone in them), neutral at every other position (the test of a conditional, the sides of equations, the
arguments of functions, the values of binding conditions); in an inconsistent context a formula is decided by it,
false at a negative position, the value that closes the goal. Same residuals on the eleven tasks below.

**Deciding literals**: a literal contradicting the context must be decided. Atoms are members of the classes of true
and false (a clash of true and false is a conflict), so that the canonical form of an atom decides it and congruence
covers `P(a)`, `!P(b)`, `a == b`; literals, true, and false are the roots of their classes (rank 0), so an equation
of two literals is decided by `Simplify.eq` without a special case. `Context.implied` decides literals by the classes
and the simplex, then by refuting the negation with a light assumption, the theories only (`Context.refutes`); other
formulas, quantified or of the connectives, by the lookup of an identical fact. Found on the way:

- Refutations closed all registered terms (`Context.close`), linear in the context: `dijkstra` 3.5 s to 8.2 s with
  1,755 refutations; with use lists (`Context.users`, the registered terms by their subterms, only those with a
  retired root renormalized) 6.1 s.
- None of the refutations on `dijkstra`, `brs1f`, `eqn3`, and `rev-2-n-u` decided anything; 90 % were of equations and
  disequations of arithmetic, where refuting adds only congruence to the simplex (an equation is infeasible in the
  convex set of the constraints only if the difference of its sides has one sign, which the simplex entails), so they
  are not refuted: `dijkstra` 3.5 s again.
- Without the lookup of formulas of the connectives, a disjunction among the antecedents repeated among the
  succedents (`(or (= (mod q$8 4) 0) (= q$8 1))` in `dijkstra`) stayed open: its parts do not decide it, since the
  context does not propagate a clause fact (unit propagation over ground clauses is open, as is the ground
  implication of `brs1f`); the lookup is kept for all formulas that are no literals.

**Factoring and conditionals whose branches agree** (`Clause.factor`, `Simplify.ite`): conjunctions of clauses
without bound variables with common disjuncts, `(A || B) && (A || C)`, are `A || (B && C)`, and dually, as in
`-prove` (`prove.Simplify.and`), so that each rest is simplified in the context of the others as literals; a
conditional whose test is not decided is one branch if the branches agree where the other applies, e.g.
`ite(0 < i, i, 0)` is `i` under `0 <= i`. Factoring changed none of the eleven residuals; the collapse took
`partial_mod_count_limited_1` from 917 to 702 characters, the residual now reads like the program
(`ite(tmp$15 <= i$14, k$13 == tmp$15, k$13 == i$14)`). Most of what remains there follows from that fact by unit
propagation over its two clauses (under `k$13 < tmp$15`, `k$13 == tmp$15` is denied, so `!(tmp$15 <= i$14)`, so
`k$13 == i$14`); unit propagation over ground clauses and conditionals among the facts is open, to be discussed for
its cost.

**Congruence merges for the simplex** (`Context.share`): when closing the classes merges two terms of arithmetic
of which one is a factor of an atom of the simplex, their equation is added to the simplex, as Z3's e-graph notifies
the theories of a merge of shared terms (`new_eq_eh`); the constraints there are not rewritten. Isabelle instead
rewrites the goal and the hypotheses with the equation (`asm_simp`, `hyp_subst`), i.e. renormalizes, which is affordable
once per tactic but not over many nested contexts. Measured on generated goals with n reads of an array and a chain of
index equations (scratch, not tracked): with bounds on the reads only, or with names for them and the chain among the
same antecedents, nothing is shared (the reads are not registered, or the halves of `nary` write the names over the
roots first) and the times are equal (n = 800: 2.9 s, n = 400: 5.5 s against 5.6 s); with the chain in nested clauses
below the names, it shares 137 to 1,735 equations and saves two rounds of ten: n = 25 1.4 s to 1.2 s, n = 100 4.3 s
to 2.7 s, n = 200 17.4 s to 7.5 s; the rounds without it are also slower each, since literals about the merged reads
stay open until a later round writes the facts over the roots. The eleven ACSL tasks are unchanged.

**What the context does not renormalize** (Dec 15, 2026): only the classes are kept current (closed with use lists),
the other parts keep the form they had when assumed. Closed since, each proportional to a merge:

- *Solutions moved* (`Context.moved`): a solution of a variable that a merge puts below another root moves to that
  root (looked up by the root), if the root has none and the solution's factors are less than it. Fired once, on a
  case made for it, with the same result as without.
- *Monomials linked* (`Context.linked`): the monomials of the simplex with a factor that a merge retires are linked to
  those with the new root, `x * y == x' * y`, and with a literal root `x * y == 3 * y`, so that products with a fixed
  factor become linear, as Z3 linearizes them. Generated goals (products with bounds, their factors merged by a chain or
  fixed in a nested clause): 10 rounds to 8, n = 200 15.4 s to 5.9 s and 2.1 s to 1.8 s; does not fire on the ACSL
  tasks.
- *Disequations in `strict`* are written over the current roots where they are checked: a nested `t < i` under
  `t <= j`, `t != j`, `i == j` closes in one round instead of two.
- *A bug on the way*: an assumed equation of arithmetic replaced the simplex and the solutions of the merged context by
  those of the context before the merge (`include` called `constrain` on itself), so that what a merge added to them
  was lost; linking showed no effect until it was fixed.

Tried and removed: *implied equalities* (Z3's equalities from bounds): after a constraint, the atoms of it and those
sharing a constraint with it, at their value in the current assignment, confirmed by two simplex checks, merged into
the classes. On the ACSL tasks 362 to 2,580 candidates checked and no equality found; on a generated chain
`x_0 <= ... <= x_{n-1} <= 5`, `5 <= x_0` with `f(x_k) == f(5)` to prove, it found 4 equalities of n (one step of the
chain per constraint) and cost up to 70 % (n = 100 4.0 s to 6.7 s). A worklist along found equalities is open.

Still kept as assumed: quantified facts and clause facts (lookup of identical facts), terms substituted from solutions
until the next round.

**Native image and other inputs** (Dec 15, 2026, 0.55.3 with the clean-up, GraalVM native image built from the
assembly, 10 s and a heap of 2 GB, `-Xmx2g`, since the native image cannot start under `ulimit -v`; load below 1.5,
each run twice, equal within 0.02 s): the eleven ACSL tasks without `-split`

| task | `-simplify` | `-prove` |
|---|---|---|
| `brs1f` (wrong) | 0.07 s, 1 goal (374) | 0.65 s, 1 (513) |
| `eqn3` | 0.07 s, closed | 1.28 s, 1 (653) |
| `half` | 0.05 s, 1 (265) | 0.14 s, closed |
| `zero_sum_const4` | 0.12 s, closed | 7.13 s, 1 (1,337) |
| `dijkstra` | 1.78 s, 1 (15,956) | killed at 10 s |
| `standard_init6_ground-2` | 0.12 s, closed | 4.08 s, 1 (2,070) |
| `rev-2-n-u` | 0.12 s, 1 (737) | 2.00 s, 1 (1,097) |
| `partial_mod_count_limited_1` | 0.12 s, 1 (702) | 2.61 s, 1 (1,172) |
| `sumt6` | 0.10 s, closed | 1.64 s, closed |
| `geo1-ll_unwindbound5` | 0.13 s, 1 (1,403) | 2.46 s, 1 (658) |
| `hard2_valuebound20` | 0.11 s, 1 (236) | 0.98 s, 1 (328) |

The JVM adds about 0.9 s to each run; the residuals are the same.

- *Dafny queries* (`examples/patterns`, `max-Impl` and `max-CheckWellFormed`; `init`, `wrong`, and two of `sum`
  from the notes of the second generation): 0.1–0.3 s native (1.1–1.9 s on the JVM), output 15–35 % smaller, none
  closed, `wrong` open as it should be; with `-seqn`, the refutation of `max-CheckWellFormed` and `sum` were closed:
  they need the instances of the axioms of the prelude by their `:pattern`s, which the cheap simplifier does not
  make (axioms are rules as written or looked up).
- *SMT-LIB* (20 satisfiable instances of the sample of the second generation, every 71st of the sorted list): 18
  outputs satisfiable by z3 like their inputs, no unsoundness seen; one killed at 10 s
  (`storecomm_invalid_t3_pp_nf_ai_00060_002`, 43 KB), one not checked (z3 takes the file name `NUM870=1.smt2` for a
  parameter); mostly under 0.5 s native, `092` 7.2 s on both, so the work of the simplifier, not the JVM; several
  outputs larger than their input, up to 30 % (`swap_*`, `hash_sat_*`), since the bindings of `let` that are used more
  than once become declared constants with an equation each (`storeinv_invalid_t1_np_nf_ai_00003_001`: 757 to 931
  characters, the formula otherwise the same), not from simplification.

**No case splits, also not local ones** (Dec 15, 2026): read over write as a conditional (`select-store-ite`) closed
`eqn3`, `zero_sum_const4`, and `standard_init6_ground-2`, not by deciding the index but because `Simplify.eq` shifted
the conditional out of the equation, `ite(t == i, v == w, a[t] == w)`, whose branches the strict conditional then
simplified each in its own context: a case split on the index, local to the atom. The same as two conditional rules
with the cases as conditions (`a[j := v][i] == w → true if i == j ==> v == w, i != j ==> a[i] == w`) is still a split,
and nested writes make it exponential (2^k contexts for k writes with open indices), so the splits are left to the
prover: `select-store-ite` is removed, and the shift of a conditional out of an equation is kept only where the
equations of both branches are decided on their own, `ite(c, 1, 0) == 0` is `!c`, which is no split. Costs: `eqn3`
(493 characters left, exactly the read over the write at `t <= i₃`), `zero_sum_const4` (220), and
`standard_init6_ground-2` (1,610) stay open; restricting the shift changed nothing else, three residuals became
slightly smaller (`partial_mod_count_limited_1` 1,009 to 923 characters).

**Against `-prove`**, both without `-split`, 10 s and 2 GB per task, goals left and the size of their text:

| task | `-simplify` | `-prove` |
|---|---|---|
| `standard_init6_ground-2` | closed, 1.3 s | 1 (2,070), 5.3 s |
| `rev-2-n-u` | 1 (737), 1.3 s | 1 (1,097), 4.1 s |
| `partial_mod_count_limited_1` | 1 (917), 1.5 s | 1 (1,172), 4.4 s |
| `sumt6` | closed, 1.3 s | closed, 3.4 s |
| `geo1-ll_unwindbound5` | 1 (1,403), 1.3 s | 1 (658), 4.8 s |
| `hard2_valuebound20` | 1 (236), 1.3 s | 1 (328), 3.2 s |

`-simplify` is three to four times as fast and leaves less, except on `geo1`, where `-prove` keeps `g1` folded
(`(= (g1 1 z$11 z$11) 0)`) and `-simplify` unfolds it by its axiom as written into a conditional over `mod`; on
`hard2`, what is left needs that `p$8` is even, i.e. `pow2_even`, whose `rem` is unfolded before the rule can match.

## The sequent `Seqn`

A sequent is in **refutation form**: `Seqn(xs, facts)` states that the facts contradict each other, for all `xs`,
i.e. the clause `forall xs. not (f₁ && ... && fₙ)`.

```scala
case class Seqn(xs: List[Var], facts: List[Fact])
enum Fact:
  case Lit(phi: Expr, concl: Boolean)      // a literal, never true or false
  case Node(seqn: Seqn, concl: Boolean)    // forall ys. not (g₁ && ... && gₘ), a quantified clause
```

- **One form for goals and refutations**: a goal `forall xs. A ==> C` is `Seqn(xs, [A, not C])`; the assertions at a
  `check-sat` are `Seqn(consts, assertions)`.
- **Building** pushes negations to the literals and flattens: conjunctions are several facts, an existential among the
  facts binds in the prefix of the sequent, a disjunction, implication, or universal is a nested node whose facts are
  the negated parts. `let` binds by equations. Bound variables are renamed apart from all others once, at building;
  steps that introduce binders (instances) rename again.
- **`concl` is for printing only**: it marks a fact that came from a conclusion; the printer puts it back as the
  conclusion, negated (`a[t] != 0` as the goal `a[t] == 0`). A node without such a fact prints its last literal as the
  conclusion. Polarity has no meaning for the logic.
- **Nodes are clauses with structure**: a fact `Node(Seqn(ys, gs))` is used like a quantified clause: its instances
  (below), and as a whole by lookup.

## The algorithm: units into the theories, nodes as frames

A fact must see all its neighbouring facts, but not itself. Instead of contexts per fact, a sequent is taken apart:
its units go into the theories as a whole and are printed back from them, and its nodes, sequents themselves, are
simplified recursively. Simplification uses everything that is known. A sequent `Seqn(xs, F)` is worked on in a **frame**, which persists across rounds:

1. **Units into the theories**: every literal among the facts is a theory fact: equations into the classes,
   comparisons into the simplex (over the roots of the classes, arithmetic in canonical form), atoms as equations
   with `true` or `false`, disequations between roots. A unit is normalized once on the way, by the rewrite rules (see
   "Rules"). Equations that the simplex implies (`x <= y`, `y <= x`) go back into the classes, until nothing changes.
2. **Instances**: the forward rules are matched at the known terms, modulo the classes, semi-naive (new terms against
   all rules, new rules against all terms); each instance simplified once, its units into the theories, the other conjuncts
   pending.
3. **Nodes as frames**: each node `forall ys. not (g₁ && ... && gₘ)` is simplified in a frame of its own on top of
   its parent's (see "Nested frames"). Inconsistent: the node is gone; units without its bound variables: they go
   into the parent's theories.
4. **Rounds** (`Simplifier.rounds`): every node is simplified again in each round, until no node changes, at most
   16 rounds. The theories are updated incrementally by what an addition touches: congruence revisits only the
   registered terms that contain a member whose root changed (use lists, `Theories.users`); after merges, only the
   known terms that contain a member of a merged class are matched again (`Instances.users`); a pending instance is
   watched by the subterms of its literals and retried only when a merge or a new unit mentions one of them, if the
   theories then decide one of its literals (`Instances.retry`). A comparison that new facts imply only through
   other monomials (`x <= 3` by `x <= y` and a new `y <= 3`) is not woken, which costs completeness, not soundness.
   Not implemented: nodes subscribed to what they depend on, so that a round simplifies only the nodes that a delta
   touches. The expensive phase (side conditions at depth, case splits) as before.
5. **Output, once**: the classes as generators (`member == root` for the members from the units, without those that
   follow by congruence), terms extracted over the classes; one comparison per linear part from the input
   with its tightest bound, without the redundant ones, each checked by removing its own bound and adding its
   negation (removing a bound leaves the tableau and the assignment as they are); the disequations not implied by the
   others, each checked by removing it; the nodes printed recursively; then `unconstrained`. The units are printed
   in order, and a unit found redundant is removed from the theories in which the later ones are printed, so that of
   two units that imply each other one is kept (`Simplifier.print`, `Theories.drop`, `Simplex.remove`, which keeps
   every bound of a constraint, not only the tightest). Implemented as one theory state per frame (`Theories`), not
   the two layers; generators are printed per unit, not per class.
6. **No check** (tried and removed, see "Self-justification"): the output is not derived back from the input.

**Extraction and printing**: extraction writes each term as the root of its class, the least member by rank, size,
and `Order` (`Classes.orient`); printing chooses which facts to write, small. Variable elimination (`Seqn.define`)
runs on the printed sequent, which is simplified again if it changed.

What each fact sees: a unit is never simplified on its own, it is regenerated from the theories, which hold all units;
a comparison or disequation sees all others by removing itself; a node sees its parent's theories and all other
nodes, but not its own rules, lookup, and forward rules (`Theories.without`). Nothing is combined, the theories are
built once per frame and extended: one addition per unit, one check per comparison and disequation at the output,
one simplification per node and round, the matching of new terms and rules.

### Self-justification, and the check at the output

**Self-justification costs completeness, not soundness.** In refutation form a sequent is `not (f₁ && ... && fₙ)`;
simplifying a fact in a context that includes the fact itself, or consequences derived from it, yields one that it
implies, a weaker conjunction, so the residual is stronger and still implies the original. What is lost is
information: from `P(b)` and the axiom `P(y) ==> y == c`, the merge `b == c` rewrites `P(b)` to `P(c)` and `b == c`
is lost; with `P(y) <==> Q(y)`, `P(a)` gives `Q(a)`, which gives `P(a)` back, and `P(a)` is dropped; a node
`forall x. x == a ==> P(x)` is dropped by its own instance `P(a)`.

**Recompute, do not track** (the plan; the check was removed). Whether a consequence may rewrite a fact depends on
whether the fact was among its premises: `a[k] == 0` from `forall i. 0 <= i < n ==> a[i] == 0` and `0 <= k < n` may
turn `a[k] + x > 5` into `x > 5`, `b == c` may not turn `P(b)` into `P(c)`. Tracking that is provenance per fact
(ACL2's parent trees), in the classes and the simplex (Farkas explanations). The plan was to simplify with
everything known and to check afterwards that the output derives every unit and node of the input, adding back what
it does not. Implemented, the check compared fact by fact and rejected every elimination of a variable (a fact on
`n$7` added back 665 times in `half`); it was removed, and fine-grained dependencies are not tracked either.

**What is done instead**: everything learned is a fact. A node without variables is not an instance source; the
rounds simplify it (`a ==> b` becomes the unit `b` once `a` holds), so what it gives is a unit of the frame, printed
from the theories, and not knowledge that would drop the node by its own consequence. The instances of quantified
nodes concern concrete terms and cannot justify their source except in degenerate cases. What remains of
self-justification weakens the output, which costs completeness, not soundness.

The theories print what they hold, so their internal consequences need no check: `x <= y` and `y <= x` become
`x == y`, the comparisons trivial over the roots.

### Layers (not implemented)

A frame was to hold two layers of theories, persistent values with `facts ⊆ full`; it holds one (`Theories`):

```
facts = the parent's full + the units       (generators printed)
full  = facts + the units of instances      (extraction, simplification, closing)
```

- **An addition goes into its layer and those above**; no rebuild: the theories are monotone and their result does
  not depend on the order of additions (roots by `Order`).
- **`facts` decides what is printed** (which members came from units), **`full` how** (extraction) and everything
  else: simplification of nodes, deciding pending instances, closing frames.
- **Rounds do not separate them**: the frame persists, rounds only count generations, which bound instantiation.

### Rules

The rules come from the definitions of the problem (`Rules(state)`, rules without source), from the axioms, and from
the nodes of the sequents. **The direction of a rule comes from the rule, not from the order of the classes**, and a
quantified equation is used either as a rule or through its ground instances, never both (see "Plan: axioms as
written" for the cases that led there):

- **Axioms** (the quantified facts directly under the top-level conjunctions of an assertion without negation) are
  taken as written, never simplified, and printed as written. An equation whose left side is an application that binds
  all variables, not arithmetic, and differs from the right side is a **rewrite rule** from left to right, the other
  literals of the axiom its conditions; it gives no instances. An atom is a rule to `true` or `false` and gives
  instances as well. Every other axiom is a **forward rule** (`∀x. x = f(g(x))` is a quantified fact, not a rule).
- **Nodes of the sequents**: an atom other than a comparison whose arguments bind all variables is a rule to `true`
  or `false`; equations give no rule, they state relations (`∀i. a[i] = b[i]`, usable from `a[t]` and from `b[t]`),
  and are forward rules, whose instances go into the classes. `forall i. 0 <= i < n ==> P(a[i])` is `P(a[i]) → true`
  if `0 <= i < n`.
- **Applied on demand**, wherever a term is simplified, modulo the classes, the conditions checked one level deeper
  (`Simplifier.rewrite`, `holds`); a match through another member of a class (`Binding.unfolded`) only if the result
  is no larger. Rules with conditions only while the depth is positive (depth 1 in the cheap phase, 3 in the
  expensive one).
- **Nodes without variables** give no instances; the rounds simplify them, so what they give is a fact of the frame.
  Unit equations need no rule: the classes are their rules (congruence closure is completion for ground equations).
- **Forward rules**: the rest (disjunctive conclusions, several literals, comparisons, equations of nodes), made into
  instances by `Instances` (step 2), bounded by generations.
- **A rule never applies inside its own node**: `Rule.source` and `Theories.without`; the rules of axioms have no
  source, they are never replaced.
- **Set of support**: forward rules match the terms of the sequent and of its instances, not terms that only the
  axioms and the prelude mention.
- **Not implemented**: roots that follow the direction of the rules (a step `t → t'` marking `t` reducible, roots the
  least members that are not reducible). With quantified equations used only as rules, the classes hold ground
  equations only, which have no direction of their own; whether the roots still need to follow the rules is open.

### Nested frames

A node is simplified in a frame on top of its parent's theories, without its own rules (`Theories.without`). It
returns a value, no reference (`Simplifier.node`, `Seqn.nested`):

- **the node in its new form**: gone if its frame is inconsistent (the clause is valid), units of the parent if only
  facts without bound variables remain, which go into the parent's theories;
- **the variables `xs` that the parent binds** for these facts: `forall ys. not (forall zs. not (h₁ && ... && hₖ))` is
  `forall ys. exists zs. h₁ && ... && hₖ`, and once the node's own `ys` are gone the `hᵢ` are facts of the parent and
  `zs` move into its prefix (`Seqn.nested`); they are renamed apart already, so the parent binds them as they are;
- **the terms without bound variables** that became known in it (knowing a term is sound; planned, not implemented:
  a frame's terms stay in it).

What is derived under the node's own facts stays inside, it holds only under them.

### Signatures

As implemented (Dec 14, 2026), abridged:

```scala
// a sequent being worked on: its bound variables, what is known in it, its units as added, its nodes
case class Frame(xs: List[Var], theories: Theories, units: List[Fact.Literal], nodes: List[Fact.Node])

// what is known in a frame: equations in the classes, comparisons in the simplex, other literals by lookup, the
// solutions of equations of arithmetic, the nodes known, the rewrite rules, the instances
case class Theories(classes: Classes, users: Map[Expr, Set[Expr]], linear: Simplex[List[Expr]], literals: Set[Expr], nodes: Set[Seqn],
    solutions: Map[Expr, (Expr, Expr)], rules: Rules, instances: Instances, conflict: Boolean, scope: Set[Var]):
  def assume(units: List[Expr], nodes: List[Seqn], generation: Int, axiom: Boolean): Theories
  def implied(phi: Expr): Boolean
  def redundant(phi: Expr): Boolean           // implied by the others, its own entry or bound removed
  def drop(phi: Expr): Theories                // for the units printed after a redundant one
  def without(node: Seqn): Theories            // the frame of a node

case class Simplifier(config: Config, state: State, depth: Int, instantiate: Boolean, except: Option[Expr]):
  def simplify(parent: Theories, seqn: Seqn): Seqn   // open, rounds, print, define
  def open(parent: Theories, seqn: Seqn): Frame      // step 1, the nodes known with their rules
  def rounds(frame: Frame, budget: Int): Frame       // step 3
  def print(frame: Frame): Seqn                      // step 5
  def settle(theories: Theories): Theories           // step 2: fresh instances derived (see derive)

case class Rule(name: String, params: List[Var], lhs: App, rhs: Expr, conds: List[Expr],
    ordered: List[(Var, Var)], source: Option[Seqn])
case class Forward(clause: Seqn, triggers: List[Expr], source: Option[Seqn])
case class Instances(patterns, bound, support, rules, terms, users, made, fresh, pending, waited):
  def assume(classes: Classes, units: List[Expr], nodes: List[Seqn], generation: Int, sourced: Boolean): Instances
  def wait(instance: Seqn, generation: Int): Instances
  def retry(keys: Set[Expr], decides: Expr => Boolean): Instances  // watched by keys, with a decided literal

object Simplex:
  def redundant(con: Constraint[A]): Boolean   // its own bound removed (remove), the tableau unchanged
```

### Earlier designs (Dec 9, 2026)

- **Halves**: each fact in the context of all others, the facts of one half simplified in the context of the other,
  recursively (about n log n additions, 2n contexts sharing structure), reused across rounds by identity. Slow: each
  context decided the pending instances it inherited and matched again; the reuse saved 5–15 % of the literals and
  changed no result.
- **Chain**: each fact in the context of the simplified facts before it, the directions alternating per round
  (commit 36ae4a81). Faster on every ACSL task than the halves, but a fact does not see all its neighbours: one implied
  only by a fact before it and one after it together is never found redundant (`half`, one goal fewer).
- **Prefix and suffix combined** (discussed, not implemented): the simplified prefix accumulated, the unsimplified
  suffix built in reverse, combined per fact by replaying one side's theory state into the other (about n²/4 entries)
  or on demand (joint classes found across two layers of merges; the simplex does not combine on demand).

## The theories

Each theory is a persistent structure with the same operations: add a unit (yielding the new state and its delta),
answer the questions of the simplifier, print what it holds; leaving a context is dropping it. Two theories and the
instances:

- **Classes with congruence** (`simplify.Classes`): union-find whose members point at their roots, roots the least
  members by a fixed order (rank, size of the term, `Order`; `Classes.orient`), so that the result does not depend on
  the order of merges (roots that follow the rules: see "Rules", not implemented); congruence by
  normalizing over the roots, after a batch of merges, the registered terms that contain a member whose root changed,
  found by use lists (`close`, `Theories.users`); the roots retired in a batch are the front of the persistent list
  of retired roots, up to the list as it was, found by identity. Atoms are members of the classes of `true`
  and `false`; disequations are pairs of roots. Arithmetic terms are in canonical form (`Poly`), equations of
  arithmetic solved for their greatest variable and substituted inside arithmetic only.
- **Linear arithmetic** (`seqn.Simplex`, new): the general simplex of Dutertre and de Moura over the monomials as
  atoms, persistent (pivots share structure), strict bounds by δ, bounds of atoms for splits and fixed values; every
  bound of a constraint is recorded, the tightest in force, so that a redundant one can be removed (`remove`).
  Integer reasoning stays with `Poly` (gcd, tightening).
- **Instances** (`seqn.Instances`): the known terms (by function), the forward rules (by the function of each trigger,
  with their source), the instances made, fresh, and pending; adding a unit registers its terms, a node registers its
  rules; new terms are matched against all rules and new rules against all terms (semi-naive), and the known terms
  with a member of a merged class again, found by an index of the known terms by their subterms (`users`), up to a
  bound on generations; pending instances are indexed by the subterms of their literals (watches, see step 4).

Clauses are nodes (with no variables of their own), not a theory: their alternatives are the frames' business and
their instances that of `Instances`.

- **Solved forms à la Shostak** (planned): the classes solve an equation into `x == t` over fresh parameters, which
  the frame binds in its `xs` (and the parent through `Result.xs` when facts move up): `2x == 3y` into `x == 3k`,
  `y == 2k`; `is_cons(x)` into `x == cons(h, t)`; `fst(p) == a` into `p == (a, b)`. The canonizer is the one we have
  (`Poly`, extraction), the solver is per theory. Open: the parameters must be less than the variables they solve
  (solutions contain only lesser factors), but the original variables should be the roots for printing, which
  projects the parameters out (`is_cons(x)`, `head(x)`; for integers a divisibility or the original equation); the
  invariant of the fact layer is then equivalence up to the parameters.
- **Bounded**: rewriting terminates if the rules do, as written (non-recursive definitions, ordered rules); the
  simplifier does not check it; instances are bounded by generations. Conditions of rules are checked at a depth, not recorded: what is
  kept is the result.

## Instantiation, after resolution

Instantiating a quantified clause at the terms of the context is resolution with the facts of the context:

- **An instance is a resolvent**: the instance of `forall ys. not (g₁ && ... && gₘ)` whose literals the context
  decides is what unit-resulting resolution (UR) derives from the clause and the unit facts. Only **productive**
  instances become facts: those that simplify, in the context, to a conjunction of literals (a unit) or to false (a
  conflict, which closes the sequent); the others stay pending until more facts decide them. The context stays a set of
  literals, Horn-like and readable, and instances do not add case distinctions.
- **Normalized by the simplifier**, once, in the context where they are made: the context is built by the simplifier,
  so an instance is simplified like any formula (arithmetic, `ite`, rules), not decided by lookup.
- **Literals as triggers** (resolution on predicates): besides the term triggers (`:pattern`, or the least
  non-arithmetic applications that bind all variables), a literal of the clause matches a fact of the opposite sign,
  modulo the classes, e.g. `$Is(c, T)` against the fact `$Is(a, T)`.
- **Set of support**: triggers match the terms of the sequent and of its instances, not terms that only the prelude
  mentions, so a large prelude does not instantiate itself.
- **Conflicting instances** (Reynolds, Tinelli, de Moura, FMCAD 2014): an instance that refutes the sequent closes
  it. Planned, not implemented: among the pending ones, those with fewest undecided literals first.
- **Pending instances**: an instance with more than one literal left waits, and is retried when the theories decide
  one of its literals (`Instances.retry`); an instance with one literal left derives its negation: its units are
  assumed, its quantified facts give rules and instances of their own, the rest waits.
- **Redundancy**: instances that the context implies are not added; facts implied by the others disappear from the
  summary (they simplify to true).

## Phases

- **Cheap**: normalization, rewriting with unconditional rules and those whose conditions hold at depth 1, the
  theories, instances whose generation is within the cheap bound.
- **Expensive**: side conditions at depth 3, case splits (accepted only if all cases close), more generations of
  instances.
- **Termination**: the rounds are bounded; rewriting terminates if the rules as written do; instances by generations.

## Output: the canonical summary

The summary of a sequent is its units printed by the theories (the classes as generators, the comparisons and
disequations that are not redundant), its nodes printed recursively, terms written over the roots of the classes,
conclusions put back (`concl`), nodes as quantified implications; what is derived (instances, rewrite steps,
congruences) is not printed. Facts that simplified to true are gone, as are units that the units printed before them
imply; a sequent whose context is inconsistent is true. At a `check-sat`, the facts are assertions again, the axioms
as written.

## Literature

- **Colored e-graphs** (Singher, Itzhaky, arXiv 2305.19203, 2023; "Easter Egg", FMCAD 2024): one base congruence
  relation and colored ones layered on it, one per assumption, sharing the terms; closest to contexts that share
  structure, but a flat set of colors, not following a formula.
- **egg and egglog** (Willsey et al., POPL 2021; Zhang et al., PLDI 2023): equality saturation with extraction;
  egglog's semi-naive evaluation matches only new tuples, which makes e-matching incremental.
- **Simplify and z3**: E-matching with triggers, generations, and new matches after merges (Detlefs, Nelson, Saxe
  2005; de Moura, Bjørner, CADE 2007); backtracking by a trail, a linear stack.
- **The simplex of DPLL(T)** (Dutertre, de Moura, CAV 2006): fixed tableau, bounds undone.
- **Contextual simplification of formulas**: Dillig, Dillig, Aiken, "Small formulas for large programs" (SAS 2010),
  each leaf under the constraint of its surroundings, by a solver; ACL2 and Nqthm rewrite each literal of a clause
  assuming the others false, ACL2 with parent trees on derived facts so that a literal is not simplified by what was
  derived from it; z3's `ctx-solver-simplify`.
- **Resolution**: unit-resulting and hyper-resolution (instances as resolvents), set of support, subsumption;
  conflict-based instantiation (Reynolds et al. 2014); Inst-Gen (Korovin).
- **Incremental maintenance**: DRed (Gupta, Mumick, Subrahmanian 1993) for replaced facts; persistent union-find
  (Conchon, Filliâtre 2007); CC(X) (Conchon et al.) for congruence with theories.

New, as far as we know: the units of a sequent printed back from their theories instead of simplified one by one,
all-but-one by removing a bound or an entry, and nested sequents as frames on the theories of their parents.

## State of the second generation (Dec 9, 2026, the chain; history)

Implemented then: `Seqn`, the theories with a new simplex, one chained context per sequent, forwarding as a theory,
case splits, with these refinements found on the examples:

- **Known terms across rounds**: the terms that a sequent contained in any round stay known in its context, which
  replaces rewriting into the classes for the purpose of triggers (`sum` of Dafny is decided: its fuel and `LitInt`
  terms stay matchable).
- **Matching again after merges**: known terms with a member of a merged class are matched again, e.g. the pattern
  `sum($LS(ly), LitInt(n))` at `sum($LS($LZ), m)` once `m == 2` and `LitInt(2) == 2`.
- **Instances by conjuncts**: the unit literals of an instance are facts at once, each other conjunct waits on its
  own; conditionals count as undecided; the terms of pending instances are known one generation further.
- **Watched literals**: a pending instance watches each literal by its theory (monomials of comparisons, terms for
  merges, atoms), new facts signal the same, and a woken literal is looked up before the instance is simplified
  again. Measured: without the watches (all pending instances after each fact) the tasks with instances take 1.5–2
  times as long, two do not finish in 20 s.

Results on the 20 ACSL tasks: 15 close as many goals as the first generation, most in similar time; fewer:
`rev-2-n-u` (27/35 against 34), `eqn3` (19 against 21), `partial_mod_count` (457 against 479), `half` and `geo1`
(one each); slower: `standard_init6` (11.7 s against 3.7 s), `partial_mod_count` (14.9 s against 6.9 s). `max`: 114
lines after the push (first generation: 175–243), `sum` closed. SMT-LIB (halves): all outputs sat, the largest `qlock`
instances time out.

## State (Dec 14, 2026)

Implemented: frames (`Frame`, `Theories`, `Simplifier`), units printed back with sequential redundancy, nodes in
rounds, rules and instances, axioms as written, incremental updates of the theories (use lists for congruence and for
matching after merges, watches for pending instances). Removed: the chain, the check at the output. Fixed on the way: the triggers of a node are found in its body without its
binder (before, `Simplify.subterms` stopped at the binder and comparisons became triggers).

On the 20 ACSL tasks with `-seqn` alone, against the first generation: the same answers on 17, `eqn3` and
`partial_mod_count_limited_1` one goal fewer each (case splits only at the top level, not under a nested `∀`),
`standard_init6` one goal left (6 s); the residual goals 2–3 times smaller (`lcm1` 4,736 to 1,329 characters,
`geo1` 2,135 to 785 before axioms as written, `hard2` 915 to 390). Idempotence: feeding the output back changes 1 of
20 (`hard2`: its axiom `pow2_double`, `∀p d. pow2(p) ∧ d = 2·p ⇒ pow2(d)`, gives neither a rule nor a trigger; when
axioms were still simplified, the first pass eliminated `d`, and the second pass used the result; see "Steps").
`max-Impl` 3.9 s, `max-CheckWellFormed` 1.5 s, `sum` closed, `wrong` open, as it should be.

Cost (`max-Impl`, whose goal is 23 nested blocks of Boogie): 888 frames for 273 distinct sequents, mostly small, each
simplified 3.3 times on average; about 3 ms per frame whatever its size. The use lists and the watches took the goal
from 3.2 s to 2.35 s, outputs unchanged on the ACSL sample; the rest is spread over the work of every frame (the
simplex, printing with redundancy, instances), the price of simplifying every node in a frame of its own (the first
generation: 0.1 s). Substituting the definitions of `let` is not the cost (without it, the same number of frames).

## Steps

Done: `Seqn` with building and printing; the theories with `seqn.Simplex`; frames with units printed back; nodes as
frames in rounds; rules and instances with semi-naive matching and generations; the cheap and the expensive phase;
case splits at the top level; axioms as written; incremental updates (use lists, watches); a cost profile.
Replaced: contexts by halves, reuse by identity, the chain (see "Earlier designs"); removed: the check.

Next, each checked on the ACSL sample, `max`, `sum`, and `wrong`:

1. **Case splits under nested quantifiers**, by a generic strategy (`eqn3`, `partial_mod_count`; postponed).
2. **Conditions that bind variables** of rules (`pow2(d) → true` if `d = 2·p`, `pow2(p)`, `p` bound by matching
   `2·p` against the term of `d`), needed for the trace equations; closes `hard2`, whose axiom `pow2_double` gives
   neither a rule nor a trigger as written.
3. **Rounds by deltas**: nodes simplified again only when a delta touches them.

The steps of the earlier plan (Dec 9), for reference:

1. **`Theories` and `Layers`** out of the current `seqn.Context`: the classes (with atoms and disequations) and the
   simplex of one layer; two layers with additions into a layer and those above, each with its delta.
2. **`Frame` with units and printing** (steps 1 and 5): units into the theories, rewriting on the way, printing once
   (generators, redundancy by removing a bound or an entry); `-debug simplify` prints the frame per round. Nodes as
   they are, no instances yet. Check: the arithmetic tasks of the ACSL sample.
3. **Nodes as frames** (step 3): `Result` returned to the parent.
4. **Rules and instances** (step 2, "Rules"): nodes as rewrite rules where they can be oriented, skipped in their own
   node; the rest as forward rules, matched by `Forwarding` into `full`. Check: `max`, `sum`, the array tasks.
5. **The check at the output** (step 6): measure how often it adds back, and what it costs.
6. **Subscribers and rounds by deltas** (step 4): pending instances and nodes redone only when a delta triggers them.
7. **The expensive phase and case splits** on the frame; measurements by component (matching, additions, checks at
   the output, simplification of nodes).

## Plan: axioms as written, equations of goals as forward rules (Dec 14, 2026)

Implemented (see "Rules"). Found on `max-Impl`, which did not terminate, and `geo1`:

- **The frame condition of Boogie**, `∀o. o != null ∧ alloc ⇒ $Heap[o] = $Heap[o]`, a hypothesis of the goal, was a
  rewrite rule from a term to itself (`Rule.from` orients by `Classes.orient`, which leaves equal sides as they are),
  and `Simplifier.simplify` took every result of `rewrite` as a step.
- **The axiom `∀x. int_2_U(U_2_int(x)) = x`** (trigger `U_2_int(x)`) was used twice: as the rule
  `int_2_U(U_2_int(x)) → x`, and through its instances as ground equations, e.g. `int_2_U(m) = u` for
  `m = U_2_int(u)`. The classes orient that equation by size and make `int_2_U(m)` the root, against the rule; the
  rule then matches `int_2_U(m)` through the member `U_2_int(int_2_U(m))` of the class of `m` and rewrites the root
  to itself. Rule and classes ordered the same equation in opposite directions.
- **The definition `∀x y z. g1(x, y, z) = rem(…)`** of `geo1` was oriented by size, as the folding rule
  `rem(…) → g1(x, y, z)`; its instances had unfolded it. After the first round the simplified axiom is an `ite` and
  gives no equation rule at all: simplifying an equation puts its sides into the normal order
  (`cuvee.simplify.Simplify.orient`), which loses the written direction.

The principle: the direction of a rule comes from the rule, not from the order of the classes; a quantified equation
is used either as a rule or through its ground instances, never both.

1. **Axioms are the quantified facts directly under the top-level conjunctions of an `assert` without negation**
   (`Assert(Axiom, …)`). Everything else belongs to the sequent: whatever an `assert` reaches through a negation (the
   VC of Boogie, `(assert (not (=> … )))`, has its frame conditions as hypotheses), quantified parts under an
   implication or disjunction at the top (`(assert (=> p (forall …)))` holds only under `p`), and ground facts.
   Cuvée's own goals are sequents anyway.
2. **Axioms are not simplified.** They are taken as written, apart from the local normalization of `Seqn.facts`
   (negations inwards, conjunctions as several facts). The sequent is simplified as now; its ground equations go into
   the classes.
3. **Axioms are classified once, at the start**, and their rules have no source node, so they are never replaced:
   - an equation whose written left side is an application that binds all variables is a rewrite rule, oriented as
     written, `lhs → rhs` with `lhs != rhs`, the other literals of the axiom its conditions; it gives no instances
     (`g1(x, y, z) → rem(…)`, `int_2_U(U_2_int(x)) → x`);
   - an atom of that kind is a rule to `true` or `false` as now, and is instantiated as well (its instances orient
     nothing);
   - everything else is a forward rule, instantiated by its triggers, its ground instances into the theories:
     `∀x. x = f(g(x))` is a quantified fact, not a rule.
4. **Quantified equations in goals are forward rules**, with triggers on both sides: `∀i. a[i] = b[i]` states a
   relation, not a definition, and should be usable from `a[t]` and from `b[t]`; each instance `a[t] = b[t]` goes into
   the classes, which pick the root. Hypotheses that are atoms keep their rules. The frame condition above then gives
   instances `$Heap[t] = $Heap[t]`, which simplify to `true`.
5. **Removed**: the condition in `Instances.assume` that skips the forward rules of nodes with an equation rule, the
   check `lhs > rhs` in `Rule.from` and `Classes.greater` (unless still needed elsewhere), and the rules of node
   equations in `Rule.from`.
6. **Evaluation**, in this order: `max-Impl` and `max-CheckWellFormed` terminate (times, goals); `geo1` proves
   `g1(1, z, z) = 0` again; the ACSL sample against the last run (goals left, goals true, residual sizes); the test
   suite, whose expected outputs may change where axioms were printed simplified (reported, not regenerated); `sum`,
   `wrong`, and the idempotence of `hard2`.

Results: the tests pass; `max-Impl` terminates (3.9 s, a stack overflow before), `max-CheckWellFormed` 1.5 s with
its refutation closed, `init` of `fuel` finishes (it timed out at 20 s); the ACSL sample leaves the same goals as
before, `geo1` proves `g1(1, z, z) = 0` again, but its residual goal is larger (812 to 1,551 characters), since `g1`
is now unfolded into its body as the definition says, where the order of sizes had folded the body into `g1`.

Open: what "the written left side" is where the parser already swapped the sides of an equation; conditional axioms
`∀x. c(x) ⇒ f(x) = t(x)` stay rules whose conditions are decided at a depth, as now; whether the equations of goals
get triggers on both sides (they get those of `Forward.triggers`, the least applications that bind all variables).

## Later, from the first plan

- **Matching by cost**: rules compiled into templates over registers, constraints solved cheapest first (heads,
  checks, enumeration through classes, views, proved conditions), an index of rules by head; relational e-matching
  (Zhang, Wang, Willsey, Tatlock, POPL 2022) for forward rules.
- **Loops**: labels for loops, preserved atoms without unrolling (Houdini).
- **Data types**: constructor hooks on merges (distinctness, injectivity), as a Shostak solver (see "The theories").

## Open

- The scope: a non-branching simplifier in front of the solver, or a prover that closes goals itself (case splits
  under nested quantifiers, unfolding until a goal closes); undecided.
- Whether definitions should fold back for printing (`geo1`'s residual goal doubled once `g1` was unfolded as
  written).
- Whether the expensive phase should run per frame when its delta is large rather than per round.
- Whether disequations between roots suffice, or the simplex needs them as well (`x != y` with bounds on Int).
- Whether literal triggers flood on preludes, and whether the set of support is enough to bound them.
- Traces and TEQ: not planned for this package.
