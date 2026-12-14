# Benchmarks

Cuvée and other verifiers run on the SV-COMP tasks and on the local benchmarks with BenchExec in the VerifierCloud.

## Running

```
./benchmark xml/<definition>.xml -r <rundefinition> -t <tasks> [-T 60s] [--vcloudCPUModel "<model>"]
```

- `./benchmark` calls `vcloud-benchmark.py` of the BenchExec fork in `~/Tools/benchexec`
  (`--no-container --vcloudMaster localhost`); the tool module `benchexec.tools.cuvee` runs `Cuvee.sh` with
  `cuvee.jar` and `z3` of the checkout, which are uploaded at the start: build and copy the jar before
  (`mill -i assembly && cp out/assembly.dest/out.jar cuvee.jar`), and do not rebuild it before the upload is done.
  The result header names the version of the jar (`-version`).
- To measure a jar other than the checkout's, e.g. one with a module of the database under test, while the checkout's
  `cuvee.jar` holds uncommitted changes of others: `--tool-directory <dir>` with `Cuvee.sh`, `cuvee.jar` and `z3` in
  `<dir>`, a path relative to the checkout (e.g. the git-ignored `out/bench/tool`; a directory outside it, e.g. in
  `/tmp`, is not available to the workers, whose runs then fail with "Cannot execute"). A definition with options of
  its own, e.g. an additional `-include`, is a copy in `out/bench/` with paths relative to it (`../../sv-benchmarks`).
- **One call per `<tasks>`**, never several `-t` in one call: tasks of different sets with the same file name get
  each other's results. Start one call per set, in parallel if needed, in the background (they take minutes).
- `-T` overrides the time limit of the definition (`-T 60s` for runs during development), `--vcloudCPUModel` its
  CPU model (the `require` of the xml).
- Limits during development: the CPU `AMD Ryzen 7 PRO 5750G with Radeon Graphics` or
  `Intel Core i7-6700 @ 3.40 GHz` (the i7-10700 does not work), `-T 120s`, the core and memory of the definitions;
  the standard sets are Arrays, Loops and the four of MonoCera, with `cuvee.xml` and `cuvee-fallback.xml`; new runs
  with `--vcloudPriority` one of `IDLE`, `LOW`, `HIGH`, `URGENT` (there is no `NORMAL`). Results of different CPUs are
  not comparable in time.
- Check the first log files of a run for a missing jar (`Unable to access jarfile`) and crashes
  (`Exception in thread`, `OutOfMemoryError`).

## Rules for runs

These are the user's rules for runs of Cuvée over many tasks or examples, locally and in the cloud.

**When.**
- Runs start only when the user asks. Up to 5 examples or tasks may run without asking, as may small subsets of
  Arrays and Loops in the cloud. For anything larger, propose the run with its size and expected duration, and wait.
- Priority (`--vcloudPriority`) only when the user asks for it for that run.

**Where.**
- Measurements and comparisons go to the VerifierCloud, not to the local machine.
- Locally only short runs: at most about 15 s per task when diagnosing one task, and what needs the local process,
  e.g. stack samples with `jstack`.
- Local batches (e.g. comparing versions on a few examples): `nice -n 19 timeout 10 java -cp <jar> cuvee.Cuvee ...
  < /dev/null`, at most 2 in parallel (`xargs -P 2`), killed runs counted apart from finished ones; on a private copy
  of the jar, since other sessions rebuild the checkout's during a run, which crashes the JVM.
- Cloud runs during development: `-T 120s`, 1 or 2 cores, 7 GB, on the Ryzen (see "Running"); compare only runs on
  the same CPU.

**Starting.**
- One `./benchmark` call per task set, each with its own name (`-n <name>`), started about 3 s apart: calls that
  start in the same second collide on the output directory and the Ivy cache.
- Check the command line argument by argument before running it, and leave no experimental or leftover calls in the
  same command: a call with wrong arguments can wait forever and block the real submissions.
- A run is running only once the output of its call says that it was submitted for every set; "try n failed" (e.g.
  `AUTHENTICATION_FAILURE`) means it was not. If a submission hangs, kill only its `./benchmark` process, never the
  shell that runs the other submissions.
- A tool directory (`--tool-directory`) takes `Cuvee.sh` from the checkout, never from another tool directory, whose
  wrapper may carry an experiment (e.g. an `-include` of a module that no longer exists); check the first log files
  for such errors at once.
- The jar that is uploaded must be the one to measure: the checkout's `cuvee.jar` may hold uncommitted changes of
  other sessions; build from HEAD in a clean worktree when in doubt.

**Watching and reporting.**
- Right after submitting, start a watcher in the background that waits until the result table of each set has its
  `Statistics:` line (polling every 60 s), and compare and report as soon as it ends, without waiting for the user.
  A failed submission writes empty tables with statistics too, so the watcher must only run on submitted runs.
- Report the counts of true, false, unknown, timeout and error against the previous run (correct results split into
  true and false, per category), not the score; `scripts/compare.py` (see "Results").

## Definitions

| file | contents |
|---|---|
| `xml/cuvee.xml` | `-svcomp -rules`: `-teq` with all modules of the database, `-prove -split -prove -split -prove` (the second round splits the disjunctions that the rules introduce), the witness (`Cuvee.svcomp`, doc/options.md); 15 min, 1 core, 7 GB |
| `xml/cuvee-fallback.xml` | the same with `-fallback -z3 -timeout 900000`, Z3 for the goals that remain |
| `xml/cuvee-acsl.xml`, `cuvee-chc.xml` | `-vcgen -z3` on `benchmarks/acsl` (the categories Arrays and Loops as in sv-benchmarks, the true tasks annotated with ACSL; `-split` for the task set `C.unreach-call.Loops-split`), `-chc` |
| `xml/cuvee-native.xml` | `cuvee.xml` with the native executable (`make native`, `Cuvee-native.sh`), which starts without a JVM: `PYTHONPATH=xml ./benchmark xml/cuvee-native.xml ...` with the tool-info module `xml/toolinfo/cuvee_native.py`, which uploads `Cuvee-native.sh`, `cuvee.native` and `z3`; the binary needs glibc 2.34 and zlib on the workers |
| `xml/cuvee-portfolio.xml` | the portfolio (see "The portfolio" below): `portfolio.py` runs Korn's fuzzer (`fuzz/`, 30 s), `-fallback -z3` and `-chc` in parallel on the native executable and prints the output of the first definite answer; `PYTHONPATH=xml ./benchmark xml/cuvee-portfolio.xml ...` with the tool-info module `xml/toolinfo/cuvee_portfolio.py`, which uploads the script, `Cuvee-native.sh`, `cuvee.native`, `z3` and the harness; the fuzzer needs `gcc` with `-m32` on the workers |
| `xml/cpachecker.xml`, `uautomizer.xml`, `korn.xml`, `symbiotic.xml`, `aise.xml`, `monocera.xml` | the other verifiers |

The definitions of Cuvée pass `-witness witness.yml`, a witness of SV-COMP for each answer to a C program
(without invariants, or with the target only), which BenchExec keeps (`<resultfiles>**/witness.*</resultfiles>`, as for the other
verifiers) in `results/<benchmark>.<timestamp>.files/`.

Run definitions and tasks of `cuvee.xml`:

| run definition | tasks |
|---|---|
| `SV-COMP27_unreach-call` | `C.unreach-call.Arrays`, `C.unreach-call.Loops` (the categories ReachSafety-Arrays and -Loops of `sv-benchmarks`, the standard sets), and `C.unreach-call.ControlFlow`, `-ECA`, `-Sequentialized`, the other categories of ReachSafety in which Korn participates (not Recursive and XCSP) |
| `MonoCera_unreach-call` | `C.unreach-call.MonoCera-Forall`, `-Max`, `-Min`, `-Sum` |
| `SV-LIB_correct-tags` | `SV-LIB.correct-tags.CoreVerification`, `SV-LIB.correct-tags.CTranslated` |
| `RAPID_unreach-call` | `Boogie.unreach-call.RAPID` (the 33 RAPID benchmarks in Boogie, [benchmarks/rapid](../benchmarks/rapid), with `-entry main`; also in `cuvee-fallback.xml` and `cuvee-chc.xml`) |

Every new module of the lemma database is part of `-svcomp`: it is listed explicitly in `Cuvee.svcomp`
(src/cuvee/Cuvee.scala) as `"-include", "teq:<module>"`, after the modules whose functions it uses, in the commit that
adds it (with doc/options.md and the module table of doc/teq.md), never through a mechanism that includes all modules
implicitly; a module that runs in the cloud only through a tool wrapper is not measured as part of Cuvée.

## Releases for SV-COMP

The fm-tools entry of Cuvée (`data/cuvee.yml` in `~/Projects/fm-tools`, branch `add-cuvee` of gitlab.com/gernst/fm-tools)
passes `-svcomp -fallback -z3 -timeout 900000` (since 0.50.18, Zenodo record 10.5281/zenodo.23607469, `scripts/zenodo.json`),
so a new version of Cuvée can change its options for SV-COMP without a change in fm-tools. At the next upload:

1. `scripts/zenodo.py package`, then `scripts/zenodo.py upload`, a new version of the last record; Zenodo dropped
   `version` from the first metadata update of a new version, so check it in the draft;
2. the user publishes the record;
3. the new DOI goes into fm-tools, with a short commit message; the merge request is the user's. Pushing to GitLab
   needs the SSH agent, outside the sandbox, and happens only when the user says so.

Commits to the repositories of sosy-lab and to the user's forks of them (fm-tools, the BenchExec fork in
`~/Tools/benchexec-cuvee`, sv-benchmarks, svcomp-bench-defs) do not say `Co-Authored-By`: their last line is
`Agentic Coding (Claude Opus 5.5)` instead, for our own commits only; the commits of other contributors stay as they
are. For the commit of 0.50.18 the user asked to omit the line entirely; ask at the next fm-tools commit which of the
two applies.

## The portfolio

[portfolio.py](../portfolio.py) is a wrapper outside the tool, which Cuvée itself does not know: it runs several
methods in parallel on a task and answers with the first definite result, after which it stops the others, since the
methods solve different tasks; Cuvée stays one method per call. The methods are a list in the script (`METHODS`):

- **fuzz**, Korn's fuzzer, for C only: the task compiled with `gcc` (`-m32` for `-arch 32`) and the harness in
  [fuzz](../fuzz) (copied from Korn, [fuzz/README.md](../fuzz/README.md)), whose `__VERIFIER_nondet_*` draw small
  values around 0 and record them, and whose `reach_error` prints `unsat` with the trace; each run ends after one
  second, runs repeat until 10 s, measured by the clock (one process at a time). A violation is answered `false`; the
  fuzzer never answers `true`.
- **fallback**, `-svcomp -rules -fallback -z3 -timeout 900000`, for C and SV-LIB: the TEQ proof, then the goals that
  remain for z3.
- **chc**, `-chc -prove -z3 -timeout 900000`, for C and SV-LIB: Horn clauses for Spacer, limited to 60 s of CPU
  time.

The options of the call are passed to every method of Cuvée (e.g. `-arch 32`, `-unbounded`, `-witness witness.yml`).
The fuzzer and `-chc` are bounded such that `-fallback` keeps most of the CPU time of the run, which SV-COMP limits
for all processes together: on the cloud runs of Oct 31, 2026 (0.53.26, 120 s), the fuzzer found 38 of the 39 false
tasks of Arrays and Loops that `-teq -fallback` does not within 2 s, and `-chc` proved its 48 true tasks of Loops
that `-teq -fallback` does not within 40 s. `-fallback` runs until it answers or the limit of the run ends it; each method runs in its own process group, which stops z3 and the
compiled task with it. The output is that of the method that answers, so the tool-info module reads it as Cuvée's
(`xml/toolinfo/cuvee_portfolio.py`, after `cuvee.py`); a line on stderr names the method. With `-witness`, each
method of Cuvée writes its own file (`witness.fallback.yml`, `witness.chc.yml`), and the one of the method that
answers is copied to the requested file. The methods of Cuvée use the native executable (`cuvee.native`,
`Cuvee-native.sh`) if it is next to the script, which starts without a JVM and uses less of the shared memory,
otherwise the jar; `portfolio.py -version` prints Cuvée's version. Two methods that ever disagree on a task are a
bug of one of them, which is investigated, never decided by majority. Open points are in TODO.md ("SV-COMP").

## Results

A run writes to `results/`:
- `<benchmark>.<timestamp>.results.<rundefinition>.<tasks>.txt`: the table of verdicts, CPU times, and the
  statistics (correct true and false, incorrect), read by `scripts/compare.py`;
- `....xml.bz2`: the same with the system information, read by the scripts of the paper;
- `<benchmark>.<timestamp>.logfiles.zip`: the output of each task, with the rules of `-rules`.

Scripts:
- `scripts/compare.py <baseline.txt> <new.txt>`: tasks lost and gained, flips, CPU time on the tasks that both
  solve; report correct results split into true and false.
- `scripts/missing.py <logfiles.zip> <tasks>`: the rules that a baseline applied to each task and that the current
  database lacks, e.g. after a migration of a module.
- `scripts/table.py`, `scatter.py`, `quantile.py`, `rules.py`, `experiments.py`: the tables, plots, and rule
  statistics of the papers ("Experiments of the paper" below, [SV-COMP.md](../SV-COMP.md)), from the most recent result
  files that meet their requirements. `experiments.py` also writes the quantile plots of SV-COMP with the legend below the plot
  (`quantile-<category>-bottom.pdf`), for slides.

## Experiments of the paper

The comparison of TEQ with other techniques (`scripts/experiments.py` makes `scripts/out/experiments.pdf` from the
newest results that meet each experiment's requirements, blanks for missing ones; the other tools from the official
results of SV-COMP 2026 in `scripts/official`, MonoCera from our run and its paper):
1. Aggregates over arrays: the 125 MonoCera tests (forall 93, max 4, min 11, sum 17), against MonoCera (our run and
   the paper's Table 3). MonoCera (TriCera, `-arithMode:math`) and the paper's other tools use mathematical integers,
   so Cuvée runs them with `-unbounded` (the task sets `MonoCera-*`).
2. SV-COMP ReachSafety-Arrays and -Loops, against the official results; no scores, which are only meaningful with
   validated witnesses.
3. Complementarity: the virtual portfolio of `-teq` and `-chc` (TEQ strong on arrays, Horn clauses on integer
   loops).
4. Annotations against automation: the ACSL tasks ([benchmarks/acsl](../benchmarks/acsl)) with `-vcgen -z3`
   (`xml/cuvee-acsl.xml`), against TEQ without annotations on the same programs.
5. SV-LIB `CTranslated` and `CoreVerification` (not `CoreValidation`, not the BTOR2 translations), against the
   participants of the demonstration category of SV-COMP 2026.
6. Ablations: teq.dfy alone against each optional module; the frequency of the rules (`scripts/rules.py`); time to
   proof.

Open: all of them with the current version at 15 min (`xml/cuvee.xml`, `cuvee-fallback.xml`, `cuvee-chc.xml`,
`cuvee-acsl.xml`), which replaces the runs of 0.46 (`-verify`, removed in 0.48.0) and their patched result files; TEQ
on the programs of the ACSL tasks; then the paper (TODO.md, "Last"). The numbers of 0.41 to 0.46 are in the git
history of ideas/experiments.md (removed Oct 31, 2026).
