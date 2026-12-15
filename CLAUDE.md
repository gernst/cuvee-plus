# Cuvée

A verification toolchain in Scala 3: frontends for SMT-LIB, SV-LIB, Dafny,
Boogie, and C produce one core representation, which transformations (verification
conditions, trace equation systems, Horn clauses, simplification) and printers
or solvers consume.

Instructions, preferences and insights of the user belong in this file or in
the documents it links, not in memory notes.

## Documentation

Read before writing or changing code (the rules in this file apply always):

- [doc/style.md](doc/style.md): coding style, incl. lowercase comments that
  explain why, and the rules for code in the core.
- [doc/architecture.md](doc/architecture.md): pipeline, packages, stages,
  frontends, tests.
- [doc/datastructures.md](doc/datastructures.md): the core.

Read when the task touches the topic:

- [doc/teq.md](doc/teq.md): trace equation systems (`-teq`, one trace per
  strongly connected component of a loop's variables), combinators, lemma
  database; its section "Working on the database" before any change of the
  database or of an example of `-teq`.
- [doc/prove.md](doc/prove.md): the deduction engine (`-prove`, package
  `prove`), simplification, rewriting, and facts that the goal does not
  mention.
- [doc/hybrid.md](doc/hybrid.md): derivatives, ODEs, parallel composition
  (`-hybrid`).
- [doc/implement.md](doc/implement.md): implementations of sorts and functions
  (`-implement`, `-include implement:<name>`).
- [doc/options.md](doc/options.md): the command line options; update it with
  every new or changed option.
- [doc/benchmarks.md](doc/benchmarks.md): runs in the VerifierCloud, definitions, results, comparison scripts;
  its section "Rules for runs" before any run over more than a few tasks, and "Releases for SV-COMP".

Look up or update when needed:

- [TODO.md](TODO.md): open problems and plans, the work queue.
- [bugs.md](bugs.md): wrong results (soundness first), errors, crashes, non-termination.
- [ideas/](ideas): proposals and experiments, not implemented (index in ideas/README.md).

## Working with the user

- Answer the user's questions right away, also mid-turn while runs are going,
  before waiting on tests or runs; no plans or proposals they did not ask for.
- Implement only when the user explicitly says so: discuss a proposal and
  wait; "sounds reasonable" is agreement with the idea, not an instruction.
- Build exactly the requested scope: "minimal" means only that, no extra
  flags, shared declarations, or module contents; extend the existing code
  path and list possible extensions as questions.
- While the user is still changing a design, compile only; docs and the
  tests (see "Commands": the full suites only for major changes) once the
  design is settled.
- Otherwise update the documentation alongside each change (README sections,
  TODO.md, docs), in the same piece of work and the same commit, unasked.
  Papers and explanatory notes (`*.tex`) only once the work has converged and
  the user has confirmed it.
- Commands of more than about 5 s (tests, builds, runs) go to the background;
  meanwhile follow other leads, also while waiting for an answer to a
  question. Keep open items in the work queue of TODO.md.
- Show test logs in the reply: the `Tests: n, Passed: n, Failed: n` lines and
  the failures, not only a summary.
- Show goals and terms as Cuvée prints them (`-print dafny`, or the SMT-LIB
  output verbatim) with the command line that produced them, never
  paraphrased; show an example by its command line.
- Report verification results as correct true, correct false, wrong true and
  wrong false, per category, not only totals.
- New algorithms need not close every goal: report which remain and why.
- Design decisions are written into files (`ideas/`, `doc/`, plans) only when
  the user says so; otherwise they are discussed in the conversation.
- Bugs (wrong results, unsoundness, crashes) go into bugs.md, plans and open
  problems into TODO.md.

## Git

- Work in the checkout /home/ernst/Projects/cuvee-plus, not in a worktree
  under a scratchpad, unless the user sets up another checkout for a piece
  of work.
- Commit only when the user explicitly says so, never on your own; when an
  item is finished (compiles, the examples and tests it affects pass),
  report and wait. Messages
  follow the usual convention: a short summary line `area: what changed`
  (at most about 72 characters, no period), a blank line, then the details
  in a body wrapped at 72 characters (one paragraph or `-` item per
  change), ending with `version X.Y.Z` when the version changes.
- Never `git push`, also not when asked to "commit and push": the user
  pushes.
- Bump `Config.version` ([src/cuvee/Config.scala](src/cuvee/Config.scala))
  in every commit that changes Scala code: second digit for major features,
  third for minor ones. Commits without Scala changes (examples, docs,
  benchmark definitions) keep the version and omit it from the message.
  Bump it also, and commit, before a jar is built for use outside the
  checkout (e.g. a cloud run), so that every jar carries its own version.
- After each commit, in the background: `mill -i assembly && cp
  out/assembly.dest/out.jar cuvee.jar` (the copy only after a successful
  build); no edits of the sources until it has compiled them.
- Other sessions work in the same checkout and commit concurrently:
  - move and delete files with plain `mv`/`rm`, stage only right before your
    own commit, and commit with explicit paths (`git commit -- <paths>`),
    the files you changed yourself, never `git status` minus the files of
    others;
  - `git diff` a file you change only for the version bump (`Config.scala`)
    right before staging, and stage only your hunks if it has others;
  - check `git status` for staged entries that are not yours; stash
    unrelated changes before the version-bump commit;
  - check a doubtful HEAD with `git worktree add --detach <dir> HEAD` and a
    compile there.
- Never commit the user's untracked scratch files (e.g. `*.dfy` at the root),
  `datatypes.dfy` and the experiments with it, or changes under
  `examples/datastructures` unless the user asks.
- Rejected tool calls may have taken effect: check `git status` and revert.
- Every feature gets tests, preferably example files whose first line is
  their command line (`// ./Cuvee.sh <options> <file>`, `; ./Cuvee.sh ...` in
  SMT-LIB and SV-LIB) with the expected
  `name.out`/`name.err`; unit tests only where the command line cannot observe
  it. Tests never write files. Regenerate changed expected outputs by hand
  (`./Cuvee.sh <options> <file> > name.out 2> name.err`, after the assembly)
  deliberately and say so; `./Cuvee.sh -test <file>` checks one.
- Test catches the bug? Stash only the fix, run `mill -i test.testOnly <suite>`.

## Commands

- `mill` is not on the PATH of the Bash tool: use
  `~/.cache/mill/download/1.1.8-native-linux-amd64` for `mill` below, always
  with `< /dev/null`. Another session's mill holds the lock and the command
  waits, so long commands go to the background. Launcher crashes
  (`MillLauncherMain`) are transient; rerun.
- Test: `mill -i test` (four groups; check every `Tests: n, Passed: n,
  Failed: 0` line, failures are marked `X`). Run the full suites only when
  something major changes (the core, a frontend, the pipeline, code that many
  commands share); otherwise check the individual examples and tests that the
  change affects (`./Cuvee.sh -test <file>`, `mill -i test.testOnly <suite>`)
  before a commit. Code that no example or test calls (e.g. `-seqn`) is
  checked on its own examples. The algorithms of
  `examples/dafny/algorithms` run only with `CUVEE_ALGORITHMS=1 mill -i test`
  (about five minutes), the examples of trace equation systems (`c/teq`,
  `dafny/teq`, and those run with `-teq` or `-slice`) only with
  `CUVEE_TEQ=1`, which a change of the engine or the database requires, the
  roundtrip suites of the printers (every example printed and parsed back)
  only with `CUVEE_PRINTING=1`, which a change of a parser or a printer
  requires. While working on the engine (`prove`), run only
  `scripts/prove/quick.sh` and the example at hand between changes;
  `scripts/prove/slow.sh` and the full suites on request or before a commit.
- Lean proofs of the stable database modules: `scripts/lean/check.sh`
  (`--regenerate` after changing a module of `MODULES` in
  scripts/lean/generate.py; see lean/README.md); `lean` works in the repository through
  `lean-toolchain`, `lake` only as `$(elan which lake)`. Hand-added premises
  go into `lean/premises.txt`, not into `requires`.
- Run: `mill -i run <options> <file>`, or `java -cp out/assembly.dest/out.jar
  cuvee.Cuvee <options> <file>` after the assembly, which leaves `cuvee.jar`
  alone. `-print` takes an argument (`-print smt2`), `-quiet` prints no output.
- Long runs use a private copy of the jar: a rebuild during a run crashes
  the JVM, and the checkout's jar may contain uncommitted changes.
- z3 by hand only with a timeout: `z3 -T:5 file.smt2`. Never z3 or
  `-monomorph` on polymorphic input, and never z3 on the goals of `-teq`
  (also not through `-verify`, and not on the lemmas of a TEQ example):
  inspect them with `-prove` and `-print`; when a goal remains, ask which
  principle of reasoning is missing, not how to close it.
- Commands that may read stdin hang otherwise: `java -jar cuvee.jar` only
  with a file, a timeout, and `< /dev/null`; mill in scripts with
  `< /dev/null`.
- The shell is fish; write multi-line scripts for bash explicitly.
- Queries of Dafny for `-prove` (examples/patterns): `dafny /compile:0
  /proverLog:x-@PROC@.smt2 /normalizeNames:0 /emitDebugInformation:1`;
  without the last option the axioms carry no `:qid`.
- Benchmarks: `./benchmark xml/<definition>.xml -r <rundefinition> -t <tasks>`,
  one call per `-t <tasks>`, by the rules of
  [doc/benchmarks.md](doc/benchmarks.md) ("Rules for runs").

## Trace equation systems

- `-teq` partitions the variables of a loop by
  the strongly connected components of their read relation, one trace per
  component, of several accumulators for a cycle (`TEQ.system`); its goals are
  for `-prove`.
- `Trace` exists only with `-teq` (declared in
  [teq.dfy](resources/cuvee/teq.dfy)); never include it implicitly or in
  preludes.
- The solvers don't have to prove `-teq` goals on their own: no trace special
  cases in the solver interface, no implicit monomorphization, no implicit
  TEQ concepts passed to the solver.
- The lemma database, its tests and examples, forward lemmas, and the runs on
  `-teq` examples follow [doc/teq.md](doc/teq.md), "Working on the database".

## Caveats

- **Combinator dependencies** have type `List(T)`, at least one, of equal
  length (`List.len`).
- **Traces have one or several accumulators** (`Trace(inits, deps, accs,
  bound, results)`): match the single case with `Trace.single`, build it with
  `Trace(init, deps, acc, bound, update)`; the components of a trace of
  several are read by `Component(S, i)` and `History(S, i)` only, never by
  tuple selectors. Only the Dafny frontend and printer know the syntax of
  several accumulators yet (`doc/teq.md`).
- **The simplifier runs only in `-prove`.** Other transforms never call it
  or its helpers (`Split` uses `prove.Normalize.lift` only).
- **Calls carry the global variables that they modify** (`Call.vars`, the
  callee's modifies clause in its order), which `Type.check` fills in; build
  calls with `Nil` before the check. `Prog.mod` includes them, so it is
  complete: no lookups of `procattrs(name).modifies` at the consumers. Local
  variables and parameters must not shadow global variables; a loop without
  modifies clause may modify what its enclosing scope may. Questions about the
  statements of a program are methods of each kind (`returns`,
  `abstracts`, `calls`), there is no `subprogs`.
- **`-prove` simplifies procedures** (`Slice`, doc/prove.md "Programs"): the
  context speaks about choices only and forgets nothing, program variables are
  bound to terms over them, expressions are written back over the variables in
  scope; the structure of the program stays (an if-then-else stays, only
  unreachable code collapses), one helper per kind of statement, the context
  built once at the top; with `-slice`, the head of a loop is its trace
  equation system (`TEQ.head`), simplified first and then attached as an
  invariant.
- **The cost of `-prove`** ([ideas/simplify.md](ideas/simplify.md)): the
  simplifier is meant to be cheap and may repeat its rounds; expensive work
  (forward lemmas, side conditions proved by simplification, `Context.fix`,
  case splits) belongs to a phase of its own. Memos keyed by the context and
  cached hashes of terms did not pay; measure with `-debug stats` before
  optimizing.
- **Function definitions pass through `-prove`** as they are; only those with
  `:rw` or `:fold` give rules.
- **Views of arithmetic as polynomials** (`Simplify.poly`, `simplify.Poly`)
  match only at the operators of arithmetic (`Expr.isArith`), never at a
  variable, a literal, or another application, which would become a
  polynomial of one factor, be built back into the same term, and match
  again without end.
- **The new simplifier (package `simplify`) keeps terms in normal form:**
  a step that changes a term and may take it out of normal form normalizes
  it again, by the rule of the reason for the change (e.g. the branch of an
  `ite` whose test the context decides, the polynomial of a term where a
  solution is substituted into it), not by normalizing everything
  again. The boolean structure (conjunctions, disjunctions, clauses) is
  exempt, since contexts take it apart in any form.
- **Choices of the new simplifier must agree on one order** (`simplify.Order`,
  after the rank of a term by its theory, `Classes.rank`: literals,
  variables, arithmetic, arithmetic with `div`/`mod`, other applications):
  the variable an equation is solved for, the solutions substituted into
  arithmetic (all factors less than the variable), the roots of classes, and
  the arguments that ordered rules permute. Solutions in terms of each other
  made the rounds cycle (each substitution changed which variable the next
  equation was solved for); check new substitutions with
  `-debug simplify`, which prints the size per round.
- **Simplifier helpers are local.** Each normalizes its own constructor, in
  one step, building with the normalizing helpers (`not(...)`, not
  `Not(...)`). The outer loops iterate. No global normal forms other than the
  canonical forms of the context (`Classes.normalize`), no further case splits.
- **Canonical forms** (doc/prove.md, "The context"): one order of roots
  (`Context.order`, variables of outer scopes and earlier binder positions
  first); solutions that are arithmetic over variables are substituted
  inside arithmetic only, never equations of traces or other terms, which
  the matcher reaches through their classes.
- **Helpers used as decisions** (e.g. `eq_(...) == True`) get
  `ctx.neutral`.
- **Expected values in unit tests** must be in the simplifier's normal form.
- **Polymorphic assertions** need `lemma name<a>(...)`; tests of polymorphic
  input only generate goals (`-quiet`), never with a solver.
- **Preludes** are injected into the stream; transforms see them, tests that
  call a `Source` directly drop `Examples.prelude(...)`.
- **Stages buffer declarations**, except goals and lemmas that are not free,
  which flush and are answered immediately, by the combination of the answers
  to their outputs (doc/architecture.md, "Answers"); filters that need the
  answers to other declarations are sink wrappers.
- **Implementations** ([doc/implement.md](doc/implement.md)): patterns are a
  function applied to all inputs, each once, possibly under applications of
  further functions with literals, which specialize it (the largest
  matching pattern wins);
  methods implement functions (possibly nondeterministically), methods are
  never implemented; the bodies of implementations are not rewritten.
- **Entry points:** `-teq` emits a goal for the entry point only and `-chc`
  starts from it (`Config.entry`: `-entry <name>`, otherwise `main` in
  C; SV-LIB starts at its `verify-call` commands); the other procedures are
  checked in the context of their calls. `-vcgen` checks every procedure
  against its contract; with an entry point, the goals of the other
  procedures and of callers of procedures without contract are `:abstract`
  (a refutation is `unknown`, not `incorrect`).
- **Dafny output need not be valid Dafny,** e.g. tuple selectors print as
  `tuple2_1(p)`, not `p.1`; do not fix such cases unless asked.
- **The Dafny dialect** declares variables (`var x: int;`) only at the
  beginning of a block; a later declaration does not parse, by design, not
  a bug.
- **SV-LIB:** `annotate-tag` and `verify-call` are the core commands
  `AnnotateTag` and `VerifyCall`; the parser resolves the terms of an
  annotation in the scope of the tagged statement, the transforms attach the
  annotations to loops and procedures when the `verify-call` flushes them
  (`State.annotated`); tags are allowed on loops and procedure bodies only;
  the goals that a `verify-call` flushes are answered `correct`,
  `incorrect`, or `unknown` by the sink, which `cuvee.py` reads as a set
  (doc/architecture.md, "Answers"). Out of scope by decision: labels and gotos,
  `define-procs-rec`, `:recurring`, `:not-recurring`, `:decreases-lex`,
  witnesses and traces.
