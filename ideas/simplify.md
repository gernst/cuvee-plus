# A new simplifier: sequents in normal form, cheap rounds, and matching by cost (plan)

Status (Dec 4, 2026): the data structure of sequents and its normalization (`src/cuvee/simplify/Prop.scala`) and the
view of terms as polynomials (`Poly.scala`) are drafts on the branch `simplify`, not compiled and not used; the rest is
a plan. The counters of `-debug stats` exist in the working tree. It follows from the work on the queries of Dafny
([patterns.md](patterns.md)), where `-prove` repeats expensive work, treats refutations and goals differently, and turns
`let` into quantified equations, and from measurements of `-prove` (below).

## Boundaries

- A new package `src/cuvee/simplify`, a transform of its own behind a new option (name open, e.g. `-simplify`).
- Code is copied from `prove` and changed freely, never shared: neither package calls the other, `-prove` stays as it
  is, and both can be compared on the same inputs.
- First target: first-order logic with arithmetic, arrays, data types, and the preludes of Dafny and Boogie. Traces,
  views, and `Slice` are not copied at first (open whether later).

## Measurements of `-prove` (`-debug stats`)

Counters per command, reported after it and at exit for an unfinished one (`Debug.count`, `Debug.stats`, `Prove.stats`):
rounds, rule attempts, matches and applications by the kind of the pattern, alternatives tried, side conditions proved,
facts renormalized, forward lemmas (saturations, triggers tried, instances new or known), view projections (and those
computed rather than found in the memo), polynomial normalizations (and the conversions in the classes, the simplifier,
and matching), case splits. Run of 10 examples of `dafny/teq` and `c/teq` and 4 SV-COMP tasks, 10 s each (0.54.0):

- **Rounds are not the problem**: the examples need 2 to 12 rounds; the slow goals (`fermat1-ll`, `egcd2-ll`,
  `standard_init7_ground-1`) are still in their first round after 8 s.
- **Almost all rule attempts fail**: 144,000 attempts, 24 matches, 6 applications (`fermat1-ll`); 282,000, 65, 58
  (`standard_init7_ground-1`); over all runs, 1.6 million attempts on applications for 571 matches.
- **Matching causes 40 to 55 % of the polynomial normalizations**: 25,000 to 36,000 in the unfinished goals, 10,000 to
  20,000 of them comparisons converted while matching, the pattern included, on every attempt.
- **Forward lemmas fire almost never in these tasks**, but their triggers are tried at every term (84,000 tries in
  `standard_init7_ground-1`, with 4,118 renormalizations of facts).
- **View projections mostly hit the memo** (325 projected, 8 computed in `fermat1-ll`); side conditions proved by
  simplification are at most a few hundred per run.
- **Function definitions were simplified for nothing**: the definitions of `teq.dfy` without `:rw`/`:fold` (`length`,
  `counter`, `consts`, `cutFrom`, `cut`) were simplified in every `-prove` stage, 0.6 to 1.4 s per run including the
  warm-up of the JVM, without a single rule applied, and their output dropped. The feature (from the first simplifier,
  Oct 3, 2026) is removed in the working tree: definitions pass through `-prove` like rules; the examples that used
  function bodies as a vehicle are goals now (`derivatives`, `factor`, `rules_ground`, `higher_order_select`,
  `rules_boogie`), the redundant ones deleted (`rules_dafny`, `rules_equations`).

The counters count events, not time; a sampling profile of an unfinished goal would turn them into time. What did not
pay before, by measurement: memos of forward instances and of contexts, cached hashes of terms ([engine.md](engine.md)
3.2, 6.1, 6.2). Not taken, by argument: re-simplifying only the positions whose context changed (a worklist), since the
context of a position is everything else and a stuck position depends negatively on all facts.

## Principles

- **Normalization of proof goals by a strategy**: theories, local simplification, and contextual conditional rewriting,
  each in its place.
- **Several passes, the simplifier cheap**: a context-free pass first (`Goal.flatten`, then local normalization), then
  contextual passes. Repeating rounds is acceptable as long as a round is cheap; expensive work (forward lemmas, side
  conditions proved by simplification, fixing variables in the simplex, case splits) is a phase of its own: cheap
  rounds to a fixpoint, one expensive step, cheap rounds again, with a bound on the expensive steps.
- **No dependency tracking across rounds**: the sequent keeps what it has learned instead.

## The sequent (`Prop.scala`)

```scala
sealed trait Prop
case class Atom(phi: Expr) extends Prop                                         // a literal, never true or false
case class Goal(bound: List[Var], assms: List[Prop], concls: List[Concl]) extends Prop   // forall bound. assms ==> concls
case class Concl(bound: List[Var], props: List[Prop])                           // an alternative, exists bound. props
object Bot extends Goal(Nil, Nil, Nil)                                          // false, no conclusion
object Top extends Goal(Nil, Nil, List(Concl(Nil, Nil)))                       // true, the empty conjunction
```

- **Building** (`Goal.from`): one function with two lists, `pos` for assumptions and `neg` for conclusions (after
  `Normalize.flatten` of `prove`): negations move a formula to the other side, except negated atoms, which are literals
  where they occur; conjunctions among the assumptions and disjunctions among the conclusions are flattened;
  existential quantifiers among the assumptions and universal ones among the conclusions bind in the prefix; `let`
  binds its variables by equations; other formulas are nested sequents among the assumptions (a disjunction, an
  implication, a universal quantifier) and alternatives among the conclusions (a conjunction, an existential
  quantifier). An alternative is the negation of the sequent with the formula as its assumption: not (forall zs.
  A ==> C) is exists zs. A && not C, the negation of each conclusion exists ws. P being the sequent ws. P without
  conclusions. `from` returns the variables in scope extended by all variables bound in the sequent, so that all bound
  variables of the result are distinct; nothing is cancelled out while building.
- **Flattening** (`Goal.flatten`), the first, cheap step of the simplifier, also after its other steps, idempotent, by
  three laws, bottom-up: **units** (`true` and `false` are absorbed into `Top` and `Bot`), **associativity** (a nested
  sequent among the assumptions that is a conjunction, a single alternative without variables and assumptions, is
  flattened into them; an alternative that is a disjunction, a single sequent without variables, into the conclusions),
  and **literals** (the sequent with a single literal as its assumption and no conclusion is the negated literal). An
  alternative is flattened as its negation, the sequent without conclusions. `flatten` moves variables into enclosing
  prefixes and relies on the bound variables being distinct, which later steps that introduce binders must keep.
- **One form for goals and refutations**: a goal `φ`, an assertion `(assert (not φ))`, and the stack of assertions at
  a `check-sat` (`Γ, Δ ⊢ ⊥`) become the same kind of sequent.
- **Open in the normalization**: `ite` of formulas and `⇔` are atoms; lifting conditionals and choices out of atoms by
  polarity (`Normalize.lift`, `Normalize.choices` of `prove`) fits into the two sides of `from`.

Planned further parts of a sequent:

- **Definitions** `x := t`, from `let`, from equations that solve a bound variable, and inside alternatives from
  equations that solve a witness; at the outermost sequent whose variables they use; substituted, kept, or printed as
  abbreviations at write-back (number of uses, size); the one-point rule drops a definition of a variable that occurs
  nowhere else.
- **Rules**: nested assumptions `forall ys. Γ ==> l = r` (or `p`, `not p`) that orient, by a pattern or by the variable
  condition; the others stay nested, or are forward lemmas if they have a trigger. The global rules (the prelude) are
  the rules of the outermost sequent; a sequent's rules apply below it. Right-hand sides and conditions are simplified
  in context, left-hand sides only by the context-free pass. Ground equations are left to the classes.
- **Goal literals move to the assumptions** if their negation is a literal of a theory: an inequality `x < y` becomes
  `y ≤ x` in the simplex (exact, tightened on Int); equations stay, since their negation is not convex; nothing moves
  under an existential quantifier; moved entries keep their origin for write-back. Open: boolean atoms.
- **Derived entries** (below).

## Each entry in the context of all others

- **Gauss–Seidel**: entries are simplified one at a time and replaced at once, so the next entry sees the simplified
  one; each step is an equivalence (`Γ' ∧ A ≡ Γ' ∧ A'`), and two entries cannot make each other true.
- **Leave-one-out over a balanced tree**, without removing facts from a context:

  ```
  round(ctx, entries):
    one entry e → simplify e in ctx
    halves L, R → L' = round(ctx + R, L)
                  R' = round(ctx + L', R)
  ```

  `O(n log n)` merges per level and round instead of `O(n²)`.
- **Closing**: an inconsistent context closes the sequent at once.

## Contexts: stored deltas, merged during the traversal

- A sequent stores its **delta** (its entries), not closed theory states, which are valid only while their parent is
  unchanged; `merge(context, delta) → context` is the one operation, for nesting and for the siblings of the tree, its
  cost proportional to the delta; the global context (prelude, declarations) is built once.
- The cost of merges in `prove` is the renormalization of facts on merges of classes, mostly the conversion of
  arithmetic `Expr → Poly → Expr` at every node (`Classes.normalize`); with canonical arithmetic and use-lists it should
  be proportional to the delta (unmeasured).

## The theory part (after CC(X))

After CC(X) (Conchon, Contejean, Kanig, Lescuyer, the core of Alt-Ergo; to read, with Krstić and Conchon,
"Canonization for disjoint unions of theories", and AC(X) by Conchon, Contejean, Iguernelala):

- **Classes**: union–find, congruence by use-lists from leaves to the terms that use them, instead of renormalizing
  facts; two hooks on a merge, local to the two classes: constructor terms of different constructors are distinct
  (inconsistency), terms of the same constructor merge their arguments (injectivity).
- **The classes live inside the context** (`simplify.Context`), next to its list of facts, from whose equations they
  are built; `assume` and `deny` stay the one way to add facts, and the context answers `implied`, `denied`, and
  `inconsistent` with both. Roots in a fixed order: literals, then variables and constants, then other terms, smaller
  ones first (`simplify.Order`); a term replaced by its root is normalized again by the rule of that reason.
- **Polynomials are the one solvable theory**: `solve` isolates a variable (on Int only one with coefficient ±1),
  `subst` substitutes values, without conversion through terms.
- **The simplex is the one relation**: inequalities over polynomials (also those moved from the goals), inconsistency
  and implied equalities.
- **Eager and incremental**: the theory states, which decide consistency at every merge. **Lazy**: the canonical forms
  of facts, needed only for matching, lookups, and triggers.
- **Data types and arrays need no theory**: their normalization is local to a term or an equation (selectors and
  testers of constructors, injectivity and distinctness, the occurs check; reads after writes decided by a query on the
  indices, constant arrays, stacked writes, extensionality of equations in goals); what is not local (exhaustiveness,
  reads whose index equality is undecided) is a case split of the expensive phase.

## Arithmetic (`Poly.scala`)

- `Poly` is no expression of the core: terms entering the simplifier are read as polynomials, terms leaving it are
  standard applications again. A polynomial has rational coefficients and its sort (`Int` or `Real`); a monomial is a
  coefficient and a list of factors, the subterms that are no arithmetic.
- The view `case Poly(sort, const, monos)` matches only at the operators of arithmetic (`Expr.isArith`), never at a
  variable, a literal, or another application, which would become a polynomial of one factor, be built back into the
  same term, and match again without end (as `prove` avoids by substituting solutions inside arithmetic only);
  `Poly(sort, const, monos)` builds the term.
- One round of non-contextual canonicalization puts all arithmetic terms into canonical form (sums and products in a
  fixed order, literals folded, degenerate cases collapsed to an atom or a literal), so that equal polynomials are
  equal terms; later steps only convert where they compute (solving, the simplex, substituting a solution) and bring
  the result back into canonical form for that term only. Integrality on Int is an invariant of the operations that
  divide (solving, primitive forms of comparisons).
- Atoms of comparisons have a normal form of their own: on Int, `0 ≤ p` is primitive (divided by the gcd of the
  coefficients, the constant rounded) and strict comparisons are tightened; `0 = p` has a sign convention.

## Matching

### How rules are matched in `prove` now

- All rules are tried in order at every term, every round (`Rewrite.apply`), without an index.
- The head is checked strictly for applications; at the top there are no alternatives, since rules are not tried at
  variables. Exceptions: a **component read** gets its projection computed (`Views.projected`) for every rule that
  failed directly, whatever its head (memoized, but the key is built on every attempt); a **comparison** pattern and the
  term are both converted to polynomials on every attempt (`Rewrite.comparison`); **sums and products** match modulo
  A/C, constants, and factors of 1, taken apart on every attempt; **guarded cases** (`Eps`) are matched case by case,
  results first, then guards, which may need proofs; **higher-order patterns** `F(…)` have no head and are bound by
  abstraction.
- All matches of a rule are computed as a list (`applyActive`, `results`), and the first is taken.
- Below the top, a subterm of the pattern that meets a variable of the term tries the definitions of that variable from
  its class; dependencies of traces are paired by a search, missing ones synthesized as `maps`.

### Cheap first steps, results unchanged

- Comparison patterns converted once, when the rule is built.
- View projections only for rules whose head could match the projection.
- The matches of a rule computed lazily, stopping at the first that applies.
- An index of the rules by the head of their left-hand side, one level, with buckets: exact heads, arithmetic (sums for
  terms of sort Int or Real, also non-sums; comparisons), always tried (higher-order patterns, cases), views. The
  candidates are merged by their position in the file, so that the rule that applies stays the same. Deeper levels
  conflict with matching through the classes.

### Constraint sets ordered by cost

A match is a set of constraints `pᵢ ≐ tᵢ` plus the side conditions of the rule, solved by repeatedly taking the cheapest
ready constraint, ties broken by the position in the pattern:

| class | constraints | effect |
|---|---|---|
| 0 | heads, literals | fail or bind, never branch |
| 1 | checks of bound values (equality, lookup in a class, closed conditions among the facts) | fail or succeed |
| 2 | enumeration: definitions of a variable from its class, A/C of sums, pairing of dependencies, cases | branch |
| 3 | higher-order abstraction | needs the instances of its arguments |
| 4 | projections of views | costs a simplification |
| 5 | side conditions proved by simplification | the expensive phase |

The cost of a head constraint depends on the term it meets: its head (class 0), another head (failure), a variable
(class 2, its definitions with that head), a component read (class 4); the alternatives and views of today's matcher
are the expensive outcomes of a head constraint. Readiness replaces the order of the lemma (`G(M(lo, hi))` waits for
`M`). Which rule applies is unaffected; only which of several matches of one rule is found first may change (A/C of
sums), which the expected outputs of the examples show.

### Templates over registers

Patterns stay `Expr`; a rule is compiled once into a **template**, its left-hand side flattened into atoms over slots,
each with its kind, cost class, the slots it binds and needs; polynomials are the payload of the arithmetic atoms.

```scala
enum Atom:
  case Head(at: Slot, fun: Fun, inst: List[Type], args: List[Slot])
  case Lit(at: Slot, value: Any, typ: Type)
  case Same(at: Slot, other: Slot)                      // a variable that occurs twice
  case Sum(at: Slot, sort: Type, poly: Poly)            // modulo A/C and constants
  case Cmp(at: Slot, sort: Type, strict: Boolean, diff: Poly)
  case HigherOrder(at: Slot, f: Var, args: List[Slot])
  case Cases(at: Slot, cases: List[(Template, Template)])
  case Combinator(at: Slot, kind: String, deps: List[Slot], body: Template)
  case Cond(phi: Expr)
```

Example, `stores-acc`, `current(stores(a, ⌊counter(0, 1, n)⌋, ⌊V⌋))[j] = earlier(j, ⌊V⌋) if 0 ≤ j < n`:

```
r0 ≐ select(r1, r2)            r2 = j
r1 ≐ current(r3)
r3 ≐ stores(r4, r5, r6)        r4 = a
r5 ≐ butlast(r7)
r7 ≐ counter(r8, r9, r10)      r8 ≐ 0   r9 ≐ 1   r10 = n
r6 ≐ butlast(r11)              r11 = V
cond: 0 ≤ r2, r2 < r10         rhs: earlier(r2, butlast(r11))
```

At `current(A)[k]` with `A = stores(a₀, ⌊I⌋, ⌊B⌋)` and `I = counter(0, 1, m)`, the heads at the root bind at once,
`stores` meets the variable `A` and is deferred, then solved through its class, `counter` likewise, the literals check,
the conditions are looked up or proved; a term `current(X)[k]` with `X` defined otherwise fails at the deferred head.

- **Registers and a trail**: slots are registers numbered in preorder (the root 0, a head binds its arguments to the
  next numbers, a rule variable gets a register at its first occurrence, later occurrences are `Same` checks); the state
  is an array and a trail (binding writes a register and pushes its number, backtracking pops to the height of a choice
  point), so the registers are a stack in the common case and O(1) per operation. One array per rule, since a rule is
  suspended while it is matched (`Context.active`). Results by continuation, stopping at the first match that applies.
  Atoms compile to instructions, as in the E-matching machine of z3.
- **The relational view**: a template is a conjunctive query (heads as atoms `R_f(args, at)` over the terms with head
  `f` and the members of classes with such a term, literals and `Same` selections, conditions that bind variables as
  atoms over the facts; `Sum`, `Cmp`, `HigherOrder`, `Cases`, `Combinator`, proved conditions as procedural atoms), after
  Zhang, Wang, Willsey, Tatlock, Relational E-Matching, POPL 2022. Rewriting binds the root and runs top-down; forward
  lemmas are queries with nothing bound, where indexes and semi-naive evaluation pay.

## Forward lemmas as explicit assumptions

- **Derived entries**: an instance of a forward lemma is an entry of the sequent, with its lemma (`:named` or `:qid`)
  and the entries it came from (the entry with the trigger and the facts its conditions used); simplified like other
  entries, placed at the outermost sequent that contains its sources, printed with its origin or left out.
- **No circularity**: an entry derived from `A` (transitively) is left out of the context in which `A` is simplified;
  otherwise `A` could be simplified away and the sequent only weakened, and a counterexample to what remains would be
  none to the goal. Derived entries stay valid when their sources change form.
- **Three states of assumptions**: *fresh* (triggers not yet tried at its terms: new entries, changed ones, new
  instances), *saturated*, and *pending* instances (lemma, substitution, remaining conditions). The forward pass tries
  triggers at the terms of fresh entries only.
- **One trigger term, everything else side conditions**; semi-naive evaluation covers the conditions: a match whose
  conditions are not all satisfied is pending and checked again, its binding conditions against new facts only.
- **One cache per matching atom** (later, if measurements ask for it): the trigger over the terms of entries, a binding
  condition over the facts, each with the items that matched it (the alpha memories of Rete, TREAT); the delta rule for
  whichever atom gets the new item. Caveats: merges of classes create new matches; the memories belong to the sequent
  level they cover; exclusion applies; they grow. Earlier memos failed because their key was the whole canonical
  context; these are keyed by the lemma and the atom and only extended, but are to be measured first.

## Loops (with traces, later)

- **Labels**: each loop gets a label as its identity, not the class of its counter (facts at a label speak about the
  state of exactly that loop); facts at a label are available in the context of its updates by lookup; lemmas mention
  labels only as variables; labels also locate invariants for witnesses.
- **Preserved atoms without unrolling** (Houdini): candidate atoms over the accumulators, kept if the initial value
  satisfies them and one symbolic step of each case of the update preserves them, relative to the other candidates.
  Invariants from outside (`-chc`, abstract interpretation) attach to labels the same way.

## Output

Write-back gives `forall xs. Γ ==> Δ` (moved literals as goals again, derived entries left out or listed on request,
definitions substituted or as `let`); at a `check-sat`, the remaining entries as assertions again, so that a script
stays a script; the prelude stays in the output, as part of the problem to be debugged. A report of the rules used per
sequent, by `:named` or `:qid`.

## Order of work

1. In `prove`: the cheap steps of matching, each measured with the counters, results unchanged.
2. In `simplify`: compile `Prop.scala` and `Poly.scala`; `-simplify` with `Goal.from`, `flatten`, and write-back;
   examples (`examples/smtlib/simplify`, Dafny) with expected outputs.
3. The theory part, `merge`, the leave-one-out tree, closing by inconsistency.
4. The cheap contextual round; templates with registers and the cost order.
5. Definitions, the one-point rule; the expensive step (forward lemmas as derived entries, proved side conditions,
   case splits); patterns (`Rule.patterned`); comparison with `-prove`.
6. Loops: labels and preserved atoms, designed on examples first.

## Open

- Do boolean atoms among the goals move to the assumptions?
- Traces and TEQ later, or never?
- The name of the option, and whether it answers goals like `-prove` (`correct` if all sequents close).
- Whether the merge hooks for constructors suffice, or arrays need one (`a[i := v] = b[i := w]` gives `v = w`).
