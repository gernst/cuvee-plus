; ./Cuvee.sh -prove examples/smtlib/prove/factor.smt2
; disjuncts common to all conjuncts and conjuncts common to all disjuncts are extracted, in formulas compared with
; the constants r1, ..., r5, so that they stay visible
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(declare-const d Bool)
(declare-const r1 Bool)
(assert (= r1 (and (or a c) (or a b))))
(declare-const r2 Bool)
(assert (= r2 (or (and a c) (and b a))))
(declare-const r3 Bool)
(assert (= r3 (and (or a b c) (or c d a) (or a c))))
(declare-const r4 Bool)
(assert (= r4 (and (or a b) (or c d))))
(declare-const r5 Bool)
(assert (= r5 (or (and a b) (and a b c))))
