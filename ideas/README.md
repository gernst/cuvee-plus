# Ideas

Proposals, plans and open points that are not implemented; a proposal is removed once it is implemented and
documented in `doc/`.

The open work and its order are the work queue of [TODO.md](../TODO.md); this directory holds the plans and the
analyses behind its items. Files marked as history record what was tried and not taken.

- [engine.md](engine.md): the engine of `-prove`: the context and its canonical forms, the arithmetic (forward
  instances in the final check, exact and symbolic division), decisions and derived facts, matching, choices and
  guards in DNF, search and speed (rounds that do not settle, bounded unrolling), the open tasks of nla-digbench by
  concept (preserved invariants, doubling, guarded increments, binary expansion), what is not done and why, the
  design notes and the history of the regressions.
- [database.md](database.md): the lemma database: the raw traces and their named folds, overlaps among the lemmas,
  what could be unified, the workarounds for gaps of the engine, cases and choices, the conditional stores (history),
  the candidates among the lemmas of the algorithms, and the decisions (removed, kept, rejected, not taken).
- [residual-goals.md](residual-goals.md): the residual goals of the unknown tasks of 0.53.22 by principle: induction
  with the iteration constraint as hypothesis, the constraint at the last iteration, reads of constant arrays,
  arguments modulo the context, ties of max and min, missing lemmas, residue counts under wrap-around, arithmetic.
- [open-tasks.md](open-tasks.md): the open tasks of 0.53.22 (cloud, 300 s) with the expected verdict true by family,
  with what each still needs.

- [slice.md](slice.md): whether `-slice` proves tasks on its own (three quarters of what `-teq` proves), why it cannot
  answer without a goal, the program as the unit of answer, `incorrect` and the fallback inside `-slice`.
- [iterator-profiles.md](iterator-profiles.md): the loop patterns of LoopAnnotator (ASE 2026, iterator
  profiles) read against TEQs: what is covered (counters, conditional stores, sums, searches), what needs new
  lemmas (enumerations of set bits as in `for_each_cpu`, wrap-around, halving, reads of `a[i-1]` as chains),
  what is hard (lists, aliasing); benchmarks in `benchmarks/loopannotator`.
- [witnesses.md](witnesses.md): verification witnesses for SV-COMP: the formats of C and SV-LIB, why TEQ
  proofs contain no invariants and how to extract them, the missing quantifiers of C witnesses, and a plan from
  trivial witnesses over the invariants of `-chc` to quantified invariants for arrays; inductive invariants for
  SV-LIB from the TEQ system without the goal (simplified, potentially lowered); the source positions
  through the scanner, the grammar and the C parser into the attributes of loops.
- [ltl.md](ltl.md): linear temporal specifications by weakest preconditions (ISoLA 2026): temporal
  `guarantees` of Dafny methods and loops with hypothesis operators, a forward generator in `-vcgen`, the
  lowering of the goals for solvers, and points of the paper to check.
- [simplify.md](simplify.md): a new simplifier in the package `simplify` (branch `simplify`): the lessons of the
  first generation (tag `simplify-closure`) and of the second (`-seqn`, removed), the decisions of Dec 15, 2026, and
  the plan of the cheap simplifier that `-simplify` now is, from the designs of the first generation and of `-prove`,
  with a prover on top: rounds at the top, rules as written with conditions that bind variables, no state across
  rounds, instances of quantified equations and comparisons of the goal; measurements against `-prove`, what the
  context does not renormalize, benchmarks of wrong VCs (twins).
- [prover.md](prover.md): a new variant of `-prove` from scratch on top of the cheap simplifier, compared against
  the current one: steps as transformations of the residual (case splits at the scope of their variables, instances,
  unfolding, counterexamples), splits accepted if all cases close or all but one (whose guard becomes a fact), each
  case by the full simplifier as in ACL2, or alternatively a search like DPLL (lookahead, failed decisions as facts,
  the dilemma rule) or a ground prover with persistent state fed by the structured facts (instances with their path
  conditions and case distinctions as ground clauses), where resolution has a place (instances where triggers fail,
  presenting the residual, learning), forwarding split between the simplifier (database `{:fw}`) and the prover (prelude
  `:pattern`s, generations), the staging of TEQ support, and findings from the work on `-simplify`.
- [patterns.md](patterns.md): `-prove` on the SMT scripts of Dafny and Boogie with their prelude as it is, whose
  `:pattern`s are rules and forward lemmas (implemented): the classification of the prelude of an example, its
  effect, and the open points (queries as the whole stack, forward lemmas in refutations, map axioms, `Lit` and fuel,
  the time of the context, a demonstration and Mariposa).
The algorithms are described in [doc/algorithms.md](../doc/algorithms.md); the observations on the code are in
[TODO.md](../TODO.md), the bugs in [bugs.md](../bugs.md).
