; ./Cuvee.sh -prove -rules examples/smtlib/prove/patterns.smt2
; axioms with :pattern are rules and forward lemmas without :rw and :fw, as in the preludes of Dafny and Boogie: the
; side of an equation that contains the pattern is the left-hand side, a pattern that is the atom of the conclusion
; makes it true or false, and otherwise the pattern is the trigger of a forward lemma; the patterns stay in the output,
; as does :qid, which names the rules that -rules counts;
; the assertions are refutations as in the queries of Dafny, except the third, which holds and is dropped
(declare-sort U 0)
(declare-fun box (Int) U)
(declare-fun unbox (U) Int)
(declare-fun lit (Int) Int)
(declare-fun len (U) Int)
(declare-fun ok (U) Bool)
(declare-fun good (U) Bool)
(declare-fun succ (U U) Bool)
(declare-fun alloc (U U) Bool)
(declare-const a Int)
(declare-const b U)
(declare-const c U)
(declare-const h U)
(declare-const k U)
(declare-const o U)

; the pattern is a proper subterm of the left-hand side
(assert (forall ((x Int)) (! (= (unbox (box x)) x) :pattern ((box x)) :qid |cast:box|)))
; the pattern is the right-hand side, which becomes the left-hand side
(assert (forall ((x Int)) (! (= x (lit x)) :qid lit :pattern ((lit x)))))
; the pattern is the negated atom
(assert (forall ((x Int)) (! (not (succ (box x) (box x))) :pattern ((succ (box x) (box x))))))
; the pattern is a term of the conclusion, which is no equation: a forward lemma
(assert (forall ((u U)) (! (<= 0 (len u)) :pattern ((len u)))))
; the pattern is the premise: a forward lemma
(assert (forall ((u U)) (! (=> (good u) (ok u)) :pattern ((good u)))))
; a multi-pattern: the first term is the trigger, the variables of the second are bound against the facts
(assert (forall ((h1 U) (k1 U) (o1 U)) (! (=> (succ h1 k1) (=> (alloc h1 o1) (alloc k1 o1))) :pattern ((succ h1 k1) (alloc h1 o1)))))

(assert (not (= (unbox (box (lit a))) a)))
(assert (succ (box a) (box a)))
(assert (=> (< (len b) 5) (<= 0 (len b))))
(assert (not (=> (good c) (ok c))))
(assert (not (=> (and (succ h k) (alloc h o)) (alloc k o))))
