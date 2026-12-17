# Command line options

```sh
./Cuvee.sh [options] file
```

The language of the input is given by the extension of `file`: `.smt2`
(SMT-LIB), `.svlib` (SV-LIB), `.bpl` (Boogie), `.dfy` (Dafny), `.c` and `.i`
(C), `.yml` (SV-COMP task definition, whose single input file is C or SV-LIB).
Without options, the input is printed in its own language after parsing and
type checking.

The transformations are applied in the order in which they are given, e.g.
`-teq -prove -split -prove`. The output options (`-print`, `-quiet`,
`-z3`, `-cvc5`, `-o`) apply to the result, wherever they appear.
`./Cuvee.sh -help` lists all options with a short description.

## Input

| Option | Meaning |
|---|---|
| `-arch 32\|64` | the data model of C input, 32 or 64 bit Linux (ILP32 or LP64), e.g. for `sizeof`; by default 64, or the data model of an SV-COMP task |
| `-unbounded` | nondeterministic values of C input are unbounded integers, unsigned ones only nonnegative, instead of within the ranges of their types; unsigned arithmetic does not wrap around |
| `-entry <name>` | the procedure where executions start, which `-teq` and `-chc` check; by default `main` in C, none otherwise (SV-LIB starts at its `verify-call` commands, where `-teq` and `-vcgen` give a goal of their own only to the procedures with a contract, `:requires` or `:ensures`, and check the others through the calls, `-chc` infers their preconditions from the calls; `-chc` needs an entry point in Dafny, Boogie, and SMT-LIB); `-vcgen` checks every procedure against its contract, and with an entry point answers a refutation `unknown` for the other procedures and for those that call a procedure without contract, whose refutation is no counterexample |
| `-include <file>` | inject `<file>` into the input after its prelude, parsed in the language of its extension; `-include <feature>:<name>` injects the module `resources/cuvee/<feature>/<name>.dfy` of a feature (`Config.features`), after the entry modules of the known features: `teq:<concept>` a module of the lemma database of `-teq` (`aggregation`, `arithmetic`, `arrays`, `counters`, `search`, `sorted`, `strides`, `unsigned`, `series`), which needs `-teq` or `-known teq`, `implement:<name>` the implementations of `-implement`, which need nothing, after their entry `implement.dfy` (no declarations yet); Dafny files can also include others themselves, `include "path"` ([architecture.md](architecture.md)) |
| `-hybrid` | inject the definitions of parallel composition into Dafny input: channels, events, the history, `send`, and `receive` |

## Transformations

| Option | Meaning |
|---|---|
| `-implement` | replace the functions that functions and methods with `{:implement pattern}` implement: by a function everywhere, by a method (possibly nondeterministic) by calls in executed expressions; put it before `-vcgen`, `-teq`, `-chc`; see [implement.md](implement.md) |
| `-instrument` | `-implement`, where the applications of functions implemented by methods with a body become those bodies instead of calls, and the calls of the client's procedures with a body their bodies, down to the implementations, e.g. for encodings that instrument the program; the inlined procedures are dropped, recursive ones are an error; see [implement.md](implement.md) |
| `-vcgen` | verification conditions for procedures by weakest preconditions: contracts, loops with invariants, termination measures, global variables, nondeterministic choice and iteration; calls by the contract of the callee, inlined if it has a body and no contract |
| `-teq` | verification conditions by symbolic execution, each loop summarized by a Trace Equation System (TEQ): the modified variables of a loop partitioned by the strongly connected components of their read relation, one trace per component, of several accumulators for a cycle, whose per-variable traces are views that `-prove` follows on demand; injects the lemma database `teq.dfy`, whose rules `-prove` applies (see [teq.md](teq.md)); calls inlined, those of callees with a contract by the contract |
| `-chc` | constrained Horn clauses for procedures, for the inference of invariants |
| `-flat` | replace arguments of predicates that are records by their fields, e.g. after `-chc` |
| `-prove` | the deduction engine of the package `prove`, contextual simplification of formulas, and of procedures by symbolic execution, with the rewrite rules of lemmas and axioms with `:rw`, for the goals of `-teq` in particular: congruence closure and a simplex as the context, matching modulo the classes and the views of traces of several accumulators, rules over whole cycles (patterns of several accumulators), and forward lemmas (`{:fw}`) (see [prove.md](prove.md)) |
| `-normalize` | the normalization of `-prove` into clauses (`prove.Normalize`) and nothing else: implications split, conjunctions among the antecedents and disjunctions among the succedents flattened, negations moved to the other side, quantifiers and `let` into the prefix; rules (`:rw`) and forward lemmas (`:fw`) are kept as they are, goals that normalize to `true` are kept as well (see [prove.md](prove.md), "Simplification") |
| `-prove:steps <n>` | the bound on the rewrite steps of `-prove` per goal and per procedure (default 1000), beyond which it reports `rewriting does not terminate` |
| `-slice` | simplify procedures with `-prove` (which it implies), where the head of each loop is its trace equation system as by `-teq`, built from the values at the entry, simplified in the context before the loop, and attached to the loop as an `invariant` over the program variables, whose remaining variables (the number of iterations, traces, values at the entry) are quantified existentially; injects the lemma database like `-teq`, whose transform does not run (see [prove.md](prove.md), "Programs") |
| `-simplify` | simplify the goals and the assertions at each `check-sat` with the cheap simplifier of the package `simplify` (see [ideas/simplify.md](../ideas/simplify.md), "Plan: the cheap simplifier"), under construction: clauses simplified in context in rounds, one phase without case splits, rewrite rules from definitions, axioms as written (conditions that bind variables), and quantified facts of the goal, instances of quantified equations and comparisons of the goal; prints what remains |
| `-rules` | report the rewrite rules that `-prove` applies to each assertion, by their names, as `(set-info :used ((name count) ...))` after it |
| `-fallback` | lower the Trace Equation Systems that remain into first-order logic for the solvers, e.g. after `-teq -prove`, a trace of several accumulators into one function per accumulator; goals and lemmas that are not free are lowered, `:abstract` if they change, polymorphic ones are errors, axioms and free lemmas over traces and lists are dropped |
| `-split` | split goals and lemmas into individual obligations `forall xs. antecedents ==> conclusion`, which the solvers report one by one |
| `-monomorph` | replace polymorphic functions by their monomorphic instances, e.g. before `-z3` |
| `-fuse` | fuse the compositions of defined functions in the requests `fuse g(f(xs), ys) = ???` of Dafny input |

## Output

| Option | Meaning |
|---|---|
| `-print <lang>` | print the output and the reports (answers, models, errors) in `<lang>` instead of the language of the input: `smt2`, `dfy`, `bpl`, `c`, `lean` (the logic only: sorts, datatypes, functions, axioms, lemmas, and goals), or `scala` (the internal representation) |
| `-quiet` | print no output, only the reports, e.g. the answers to the goals and the errors, which go to stderr (stdout with `-o`) |
| `-linewidth <n>` | lay out the output for lines of `<n>` characters (default 80) |
| `-no-unicode` | print Dafny and Boogie without unicode: indices after `$` (`x$0` for `x₀`, also inside names, `tuple$2_0`), `butlast(S)` for `⌊S⌋`, and `omega$3` for the placeholder `ω₃`, which the parsers do not read back (no roundtrip tests) |
| `-known <features>` | omit the declarations with the comma-separated attributes `<features>` from the output, e.g. `dfy,teq` (a C program without the logic of its Dafny source, where `teq` keeps the declarations and lemmas of the lemma database out of the output) |
| `-o <file>` | write the output to `<file>` and the reports to stdout |

## Solvers and answers

| Option | Meaning |
|---|---|
| `-z3`, `-cvc5` | pass the output to the solver, which checks it: goals and lemmas that are not free are answered `correct`, `incorrect`, or `unknown` (`unknown` instead of `incorrect` if the goal is `:abstract` or applies a function declared `:abstract`), without solver `correct` for `true`, `incorrect` for `false`, and `unknown` otherwise, combined from the answers to the outputs of a goal (e.g. the parts of `-split`, `correct` if a transform reduced it to `true`); the program is incorrect if one answer is `incorrect` and correct if all are `correct`; `-chc` answers its `check-sat` `correct` for `sat` and `incorrect` for `unsat`; assertions and `check-sat` are passed through, the answers to queries are reported; lemmas with the attribute `free` (Dafny lemmas without a body) are assumed like axioms; procedures need `-vcgen`, `-teq`, or `-chc` first, otherwise they are unsupported and not checked |
| `-timeout <ms>` | timeout per solver query in milliseconds (default 1000) |
| `-witness <file>` | write the witness of SV-COMP (format 2.0) for the verdict of its answers (`incorrect` if one is, `correct` if all are) to a C program or to an SV-COMP task whose input is C to `<file>`: for `correct` a correctness witness, an invariant set without invariants, which leaves the proof to the validator; for `incorrect` a violation witness whose single segment is the target, the call of `reach_error` (or `__VERIFIER_error`), which leaves the search for the path to the validator, if the program has exactly one call (the failing assertion is not known); nothing for `unknown` and for other inputs, e.g. SV-LIB (see [ideas/witnesses.md](../ideas/witnesses.md)) |
| `-svcomp` | as the first argument (`Cuvee.main`), the options of SV-COMP (`Cuvee.svcomp`), followed by the other arguments: `-teq` with all modules of the lemma database, each listed explicitly (`-include teq:<module>`, `teq:series` last), `-prove -split -prove -split -prove -witness witness.yml`; the fallback to z3 is passed after it, `-svcomp -fallback -z3 -timeout 900000`; the benchmark definitions `xml/cuvee.xml` and `xml/cuvee-fallback.xml` pass it |

## Debugging and tests

| Option | Meaning |
|---|---|
| `-debug <modules>` | print the steps of the given comma-separated modules, e.g. `simplify,rewrite` (the steps of the traversal and of the rewrite engine of `-prove` that change an expression, in the language of the output, where `rewrite` includes the views of traces of several accumulators, `match` the matches through the definitions of variables, the rules whose left-hand side has the head of a term but does not match it, and arguments of higher-order variables whose variables are not bound yet, `conditions` the closed side conditions that fail, `forward` the instances of forward lemmas (`{:fw}`), and `views` the misses of the memo of views, see [prove.md](prove.md)) or `solver` (the communication with the solvers) |
| `-test <file>` | run the example `<file>` with the command line of its first line and compare with the expected `name.out` and `name.err` |
| `-help` | list the options |
| `-version` | print the version |

## Examples

```sh
./Cuvee.sh -vcgen -z3 examples/dafny/vcgen/max.dfy              # verify methods
./Cuvee.sh -chc -entry max -z3 examples/dafny/vcgen/max.dfy     # infer invariants
./Cuvee.sh -vcgen -print smt2 examples/dafny/vcgen/max.dfy      # show the goals
./Cuvee.sh -teq examples/dafny/vcgen/sum.dfy                    # Trace Equation Systems
./Cuvee.sh -teq -z3 examples/dafny/vcgen/max.dfy                # loop-free, by symbolic execution
./Cuvee.sh -chc -z3 examples/c/horn/count.c                     # C, invariants by Horn clauses
./Cuvee.sh -svcomp -fallback -z3 -timeout 900000 task.c        # as in SV-COMP
```
