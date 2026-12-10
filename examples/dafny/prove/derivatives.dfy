// ./Cuvee.sh -prove examples/dafny/prove/derivatives.dfy
// derivatives (x, y :: e)' by the rules of dL: constants, variables, sums, the product rule, comparisons, and conjunctions,
// the chain rule for other functions is not applied; a derivative of a term is compared with r, so that it stays visible
function f(x: real): real
lemma d1(x: real, y: real, c: real, r: real) ensures (x :: c + 2.0)' == r {}
lemma d2(x: real, y: real, c: real, r: real) ensures (x :: x)' == r {}
lemma d3(x: real, y: real, c: real, r: real) ensures (x, y :: x + y)' == r {}
lemma d4(x: real, y: real, c: real, r: real) ensures (x :: x - c)' == r {}
lemma d5(x: real, y: real, c: real, r: real) ensures (x, y :: x * y)' == r {}
lemma d6(x: real, y: real, c: real, r: real) ensures (x :: c * x)' == r {}
lemma d7(x: real, y: real, c: real) ensures (x :: x < c)' {}
lemma d8(x: real, y: real, c: real) ensures (x, y :: x == c * y)' {}
lemma d9(x: real, y: real, c: real) ensures (x, y :: c <= x < y)' {}
lemma d10(x: real, y: real, c: real, r: real) ensures (x :: f(x))' == r {}
