# A new simplifier: sequents whose theory states persist, so that costly steps are not repeated

Status (Dec 9, 2026): two generations on the branch `simplify`.

- **First generation** (package `simplify`, `-simplify`, tag `simplify-closure`): formulas in clause normal form,
  rebuilt contexts in every round, peephole rules as rewrite rules modulo the classes, a cheap and an expensive
  phase, case splits, instances of quantified facts closed in the context. Results in `notes/` (not tracked) and below.
- **Second generation** (package `simplify.seqn`, `-seqn`): the design of this document, under construction.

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

## Parts, layers, and the context of a fact

The facts of a node are arranged in a balanced tree of **parts** (as `nary` does): a leaf is a fact, a pair has two
parts and the **layers** that each side contributes to the other.

```
context(left)  = base + layer(right)        -- right as it was
context(right) = base + layer(left')        -- left simplified
```

- **A layer is a persistent snapshot** of the theories after its facts, sharing structure with its base (immutable
  maps), together with its **delta**: what changed (merged classes, atoms with new bounds, new instances). A list of
  maps per layer was the alternative; it buys nothing, since a layer whose base changes must be rebuilt anyway (its
  merges and pivots depend on the base), and lookups through a list cost its depth.
- **A fact never sees its own layer**: the context of a part excludes the part, so two facts cannot make each other
  true. This is also why derived information is not simply kept when its facts change: `left` was simplified using
  `right`, `right` using `left'`; the old layer of `right` with `left` again is circular.
- **Reuse by identity**: a part remembers the context it was simplified in and its result; it is simplified again only
  if its fact changed or its context is another object. Layers of parts that did not change are reused across rounds,
  with everything they contain: classes, bounds, instances, rewrite equations. Later: only if the delta of the context
  meets the terms of the fact (dirty literals), which turns the rounds into a worklist.
- **The tree keeps its shape**: a leaf that becomes several facts becomes a subtree, one that becomes true an empty
  part; the layers of the other parts stay valid.

## The theories

Each theory is a persistent structure with the same three operations: add a fact (yielding the new state and its
delta), answer the questions of the simplifier, and nothing else; leaving a context is dropping it.

- **Classes with congruence** (`simplify.Classes`): union-find whose members point at their roots, roots by a fixed
  order (rank, size of the term, `Order`), so that the result does not depend on the order of merges; congruence by
  normalizing the registered terms over the roots after a batch (`close`). They hold equations from facts, from
  rewriting, and from instances.
- **Linear arithmetic** (`seqn.Simplex`, new): the general simplex of Dutertre and de Moura over the monomials as
  atoms, persistent (pivots share structure), strict bounds by δ, bounds of atoms for splits and fixed values, its delta
  the atoms whose bounds changed. Integer reasoning stays with `Poly` (gcd, tightening).
- **Literals and clauses**: the other literals by lookup, the nodes among the facts (quantified clauses) for
  instances and lookup.
- **Solutions**: equations of arithmetic solved for their greatest variable, substituted inside arithmetic only.
- **Forwarding** is a theory, too: the known terms (by function), the rules of the quantified clauses (by the function
  of each trigger), the instances made and pending; adding a fact registers its terms and, if it is a clause, its
  rules, and matches new terms against all rules and new rules against all terms (semi-naive), up to a bound on
  generations.

## Rewriting into the classes

A rewrite step `t → t'` is an equation: it merges the classes of `t` and `t'` in the context where it was found, and
the root of the class, the least member by the fixed order, is what the summary prints (extraction).

- **No term is lost**: `LitInt(2)` and `2`, `sum($LS($LZ), n)` and `sum($LZ, n)` stay members of one class, so rules
  and triggers keep matching them; the fuel of Dafny needs no special treatment, the synonym and the definition both
  just add equations.
- **Unconditional rules** give equations valid everywhere; **conditional ones** are valid in the context where their
  conditions held and go with it. This keeps the decision that proved side conditions are not facts: what is kept is
  the result of the rewrite, in the layer that justified it, dropped with that layer.
- **Bounded**: the rules terminate as rewriting (ordered rules, non-recursive definitions), each term adds its chain
  of rewrites; instances are bounded by generations.

## Instantiation, after resolution

Instantiating a quantified clause at the terms of the context is resolution with the facts of the context:

- **An instance is a resolvent**: the instance of `forall ys. not (g₁ && ... && gₘ)` whose literals the context
  decides is what unit-resulting resolution (UR) derives from the clause and the unit facts. Only **productive**
  instances become facts: those that simplify, in the context, to a conjunction of literals (a unit) or to false (a
  conflict, which closes the sequent); the others stay pending until more facts decide them. The context stays a set of
  literals, Horn-like and readable, and instances do not add case distinctions.
- **Normalized by the simplifier**, once, in the context where they are made: the layer is built by the simplifier, so
  an instance is simplified like any formula (arithmetic, `ite`, rules), not decided by lookup.
- **Literals as triggers** (resolution on predicates): besides the term triggers (`:pattern`, or the least
  non-arithmetic applications that bind all variables), a literal of the clause matches a fact of the opposite sign,
  modulo the classes, e.g. `$Is(c, T)` against the fact `$Is(a, T)`.
- **Set of support**: triggers match the terms of the sequent and of its instances, not terms that only the prelude
  mentions, so a large prelude does not instantiate itself.
- **Conflicting instances first** (Reynolds, Tinelli, de Moura, FMCAD 2014): an instance that refutes the sequent
  closes it; among the pending ones, those with fewest undecided literals are tried first.
- **Redundancy**: instances that the context implies are not added; facts implied by the others disappear from the
  summary (they simplify to true).

## Phases

- **Cheap**: normalization, rewriting with unconditional rules and those whose conditions hold at depth 1, the
  theories, instances whose generation is within the cheap bound.
- **Expensive**: side conditions at depth 3, case splits (accepted only if all cases close), more generations of
  instances. Since layers persist, an expensive step done for a part is not repeated as long as its context is the same.
- **Termination**: the rounds are bounded; rewriting terminates by the order; instances by generations.

## Output: the canonical summary

The summary of a sequent is its facts written over the roots of the classes of their context, conclusions put back
(`concl`), nested nodes as quantified implications; what is derived and cached (instances, rewrite equations, the
classes, the simplex) is not printed. Facts that simplified to true are gone; a sequent whose context is inconsistent
is true. At a `check-sat`, the facts are assertions again.

## Literature

- **Colored e-graphs** (Singher, Itzhaky, arXiv 2305.19203, 2023; "Easter Egg", FMCAD 2024): one base congruence
  relation and colored ones layered on it, one per assumption, sharing the terms; closest to the layers, but a flat
  set of colors, not a tree following a formula, and not persistent across simplification rounds.
- **egg and egglog** (Willsey et al., POPL 2021; Zhang et al., PLDI 2023): equality saturation with extraction;
  egglog's semi-naive evaluation matches only new tuples, which makes e-matching incremental.
- **Simplify and z3**: E-matching with triggers, generations, and new matches after merges (Detlefs, Nelson, Saxe
  2005; de Moura, Bjørner, CADE 2007); backtracking by a trail, a linear stack.
- **The simplex of DPLL(T)** (Dutertre, de Moura, CAV 2006): fixed tableau, bounds undone.
- **Contextual simplification of formulas**: Dillig, Dillig, Aiken, "Small formulas for large programs" (SAS 2010),
  each leaf under the constraint of its surroundings, by a solver; ACL2 and Nqthm rewrite each literal of a clause
  assuming the others false; z3's `ctx-solver-simplify`.
- **Resolution**: unit-resulting and hyper-resolution (instances as resolvents), set of support, subsumption;
  conflict-based instantiation (Reynolds et al. 2014); Inst-Gen (Korovin).
- **Incremental maintenance**: DRed (Gupta, Mumick, Subrahmanian 1993) for replaced facts; persistent union-find
  (Conchon, Filliâtre 2007); CC(X) (Conchon et al.) for congruence with theories.

New, as far as we know: a tree of contexts that follows the sequent, held at once and persistent across rounds, with
the discipline that a fact never sees its own layer.

## State of the second generation (Dec 9, 2026)

Implemented: steps 1–6 (`Seqn`, the theories with a new simplex, parts and layers reused by identity, forwarding as a
theory, terms known across rounds, case splits), with these refinements found on the examples:

- **Known terms across rounds**: the terms that a sequent contained in any round stay known in its context, which
  replaces rewriting into the classes for the purpose of triggers (`sum` of Dafny is decided: its fuel and `LitInt`
  terms stay matchable).
- **Matching again after merges**: known terms with a member of a merged class are matched again, e.g. the pattern
  `sum($LS(ly), LitInt(n))` at `sum($LS($LZ), m)` once `m == 2` and `LitInt(2) == 2`.
- **Instances by conjuncts**: the unit literals of an instance are facts at once, each other conjunct waits on its
  own; conditionals count as undecided; the terms of pending instances are known one generation further.
- **Watched literals**: a pending instance watches each literal by its theory (monomials of comparisons, terms for
  merges, atoms), new facts signal the same, and a woken literal is looked up before the instance is simplified again.

Results on the 20 ACSL tasks: 13 close as many goals as the first generation; `rev-2-n-u`, `eqn3`, `array_init`,
`geo1` close fewer; `standard_init6` (53/53) and `partial_mod_count` take 13–20 s against 4–7 s. `max`: 116 lines
after the push (first generation: 175–243), `sum` closed. SMT-LIB: all outputs sat, the largest `qlock` instances time
out.

**Measured cost**: deciding pending instances dominates (stack samples: `derive` and its lookups in most samples),
since each of the about 2n contexts of the halves decides the instances it inherits anew. Reuse of contexts across
rounds by identity reuses 5–15 % of the literals. Next: instances decided once per sequent with **provenance**, the
facts they used, so that a half uses an instance fact only if its provenance does not contain a fact of that half;
or a flat context per sequent with explanations in every theory, as SMT solvers have.

## Steps

1. This plan; `Seqn` with building and printing; `-seqn` prints the summary without simplifying; examples read back.
2. The theories: `seqn.Simplex`, the context (classes, simplex, literals, clauses, solutions); the cheap
   simplification of literals by parts and layers, rebuilt every round. Check: the ACSL sample and the SMT-LIB sample
   as with `-simplify`.
3. Persistence: parts remember their context and result; reuse across rounds by identity. Check: same results, fewer
   steps (`-debug stats`).
4. Forwarding as a theory, instances normalized by the simplifier, productive ones as facts, pending ones retried,
   literal triggers. Check: `max` and the ACSL tasks with quantified invariants.
5. Rewriting into the classes. Check: the Dafny queries with fuel (`sum`).
6. The expensive phase: side conditions at depth, case splits, more generations.
7. Dirty literals by deltas instead of identity; measurements.

## Later, from the first plan

- **Matching by cost**: rules compiled into templates over registers, constraints solved cheapest first (heads,
  checks, enumeration through classes, views, proved conditions), an index of rules by head; relational e-matching
  (Zhang, Wang, Willsey, Tatlock, POPL 2022) for forward rules.
- **Loops**: labels for loops, preserved atoms without unrolling (Houdini).
- **Data types**: constructor hooks on merges (distinctness, injectivity).

## Open

- Whether the expensive phase should be per part (when a part's context is new) rather than per round.
- Whether literal triggers flood on preludes, and whether the set of support is enough to bound them.
- Traces and TEQ: not planned for this package.
