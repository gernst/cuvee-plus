# Patterns as rules: SMT scripts of Dafny and Boogie under `-prove`

Goal: `-prove` simplifies the queries that Dafny and Boogie send to z3 (`dafny /compile:0 /proverLog:x@PROC@.smt2
/normalizeNames:0 m.dfy`), with the prelude as it is, to a readable residual obligation, e.g. for a tool paper on
debugging SMT scripts. The prelude carries no `:rw` or `:fw`; its `:pattern`s take their place. Its termination is
trusted, since the prelude is engineered for E-matching: no order is searched or checked, the bound on the steps
(`-prove:steps`) remains the only safeguard.

Implemented (doc/prove.md, "Rewriting"; doc/architecture.md, the SMT-LIB frontend): the patterns of the quantifier at
the top of an assertion are attributes `:pattern` of the assertion, printed back into the quantifier, and
`Rule.patterned` makes each conjunct of the conclusion a rule (the side with the pattern on the left) or a forward
lemma (the first term of the pattern as its trigger). Example: [examples/patterns](../examples/patterns), the maximum
of an array with a wrong invariant and the queries of Dafny 4.11 for it with their outputs, which no test runs.

## The prelude of the maximum of an array

The 43 quantified axioms before the `push` of `Impl___module.__default.Max`, classified by a script that was not
kept:

| pattern | count | becomes |
|---|---|---|
| a proper subterm of a side (inverses `U_2_int(int_2_U(x)) = x`, tags) | 16 (+1) | rule of that side |
| equal to a side (`LitInt(x) = x`, `$IsAllocBox($Box(v), t, h) = $IsAlloc(v, t, h)`) | 10 | rule |
| equal to the conclusion atom (`$Is(intType, v, TInt)`) | 2 | `p → true` |
| multi-pattern, implications (`$HeapSucc` monotonicity, transitivity) | 7 | forward lemma |
| in the premises only (`$IsBox(bx, TInt) ⇒ …`) | 4 | forward lemma |
| inside the conclusion, not a side (`0 <= _System.array.Length(o)`) | 2 | forward lemma |
| none (Boogie's map axioms `MapType0Select`/`MapType0Store`, `:weight 0`) | 6 | facts, unused |

The `$Is` axiom of `array` has one pattern on each side: the first, equal to the left-hand side, orients it.

Results (0.53.29 plus this change, `./Cuvee.sh -prove -rules -print dfy`, outputs in examples/patterns):

- `CheckWellFormed`, which Dafny verifies, becomes `(assert false)` in 8 s: the rules alone prove it.
- `Impl`, which Dafny does not verify, stays open, in 67 s instead of 16 s without the rules. Applications by `:qid`:
  `LitInt(x) = x` (112:29) 24, `$Is(intType, v, TInt)` (251:14) 221, `$IsAlloc(intType, v, TInt, h)` (313:14) 200,
  `0 <= _System.array.Length(o)` (588:15) 31, the axioms of the program (`unknown.0:0`, the same `:qid` for all of
  them) 886. No `LitInt` remains in the query (24 before), 16 of 45 `MapType0Select`, 7 of 16 `IndexField`.
- The time goes to the forward lemmas: 12 of 15 samples of the stack are in `Forward.saturate`, deciding the
  conditions of an instance, which renormalizes the facts (`Context.renormalize`, `Classes.normalize`). Boogie's
  query is a chain of blocks whose premises mention `_System.array.Length(a#0)` again and again; each premise
  assumed fires the triggers at all its terms, and each instance is simplified again before it is found known: in
  25 s, `0 <= _System.array.Length(a#0)` was derived 563 times, `$Is(intType, int_2_U(_System.array.Length(a#0)),
  TInt)` 133 times. Instances are not memoized by decision (doc/prove.md, "Forward lemmas"); an instance that
  matches a fact before it is simplified could be skipped.

## A separate step for the queries (planned)

A transform in front of `-prove` (name open, e.g. `-goals`), syntactic and equivalence-preserving, which does not call
the simplifier:

1. **One goal per scope.** `push` flushes, so at the `check-sat` after it the pending commands are the declarations
   and assertions of the scope; the transform returns the declarations and the goal `δ₁ ∧ … ⇒ φ` of the assertions,
   a negated `δᵢ = ¬φ` as the conclusion, and consumes the `check-sat` (`None` as its flush, like `Horn` the
   `verify-call`); the answer is `correct` for `unsat`. The local constants stay constants of the scope. A further
   `check-sat` in the same scope (Boogie's after blocking an error) has only its new assertions pending, the earlier
   ones are in the flat `prefix` without the boundary of the scope: consumed for now; otherwise the transform would
   need the prefix of the innermost scope (`Stage.stack`).
2. **Let by the number of uses.** Bindings used once are substituted, shared ones stay definitions in front of the
   goal; boolean variables that only remain as premises are dropped. Now, `-split` treats a `let` as an atom (no case
   in `Split.assert` and `Split.assume`), and `-prove` turns it into `∀ xs. xs = args ⇒ body` among the succedents
   and `∃ xs. xs = args ∧ body` among the antecedents (`Normalize.flatten`, before each round of `Simplify`), which
   are the block variables `anon…_correct` with their equations in the output.
3. **Free tag premises.** A premise `f(c̄) == k` or `f(c̄) + k == 0` with ground arguments whose symbol occurs nowhere
   else is dropped (`ControlFlow`), equivalently, since the premises can be satisfied together; the labels may stay
   attributes of the obligations.

The prelude stays in the output, as part of the problem to be debugged.

Deferred: folding the heap encoding into notation (`read(h, a, k)` by `{:fold}`), which would interact with the rewrite
rules of the prelude.

## Open

- **Refutations.** A query is `push`, local declarations and assertions, `check-sat` (possibly several: Boogie blocks a
  found error by an assertion and checks again), `pop`. Each `check-sat` is the query `Γ ∧ Δ ⊢ ⊥` of the global
  assertions `Γ` and those of the open scopes `Δ`; no single `(assert (not φ))` is the goal. `-prove` simplifies each
  assertion on its own instead. For display, `Γ ⊢ ¬(δ₁ ∧ … ∧ δₙ)` may be written with a negated `δᵢ = ¬φ` as
  conclusion `φ`, which is sound for any choice of `i`; simplifying the assertions under each other must not be
  circular (`δ₁` true by `δ₂` and vice versa).
- **Forward lemmas in refutations.** `(assert (not (=> (< (len b) 5) (<= 0 (len b)))))` becomes `(< (len b) 0)`
  although the forward lemma `0 <= len(u)` fires at `len b`, while the goal `(=> (< (len b) 5) (<= 0 (len b)))` is
  proved; the same with `:fw`, so the refutations that Dafny writes miss the facts of forward lemmas.
- The map axioms carry no pattern, but the reads of the heap need them: a rule module (`-include`) or Boogie's map
  types as the arrays of the core.
- `Lit` and fuel (`$LS`, `$LZ`) guard the unfolding of Dafny functions; rewriting `Lit` away first leaves those rules
  without matches. To check on a program with recursive functions.
- Patterns of nested quantifiers are dropped (z3 infers them), as is `:weight`. Dafny emits `:qid` only with
  `/emitDebugInformation:1` (Boogie's default), and names all axioms of the program `unknown.0:0`.
- The time of the forward lemmas on these queries (above).
- The demonstration: the wrong invariant reduced by `-prove -split -prove -print dfy` to the residual obligation with
  a counterexample. Evaluation on Mariposa (Zhou et al., FMCAD 2023): size of the queries and stability under z3
  before and after.
