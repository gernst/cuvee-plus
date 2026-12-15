// ./Cuvee.sh -normalize examples/dafny/prove/normalize.dfy
// -normalize: the clauses of -prove and nothing else, nested implications split, conjunctions among the antecedents
// flattened, negations moved to the other side, the existential quantifier among the antecedents into the prefix;
// the rule g_id is kept as it is; the goal trivial stays, since normalization does not decide a ==> a
function g(x: int): int

lemma {:rw} g_id(x: int)
  ensures x >= 0 ==> g(x) == x

lemma nested(a: bool, b: bool, c: bool, d: bool)
  ensures (a && b) ==> (c ==> !(d || g(0) == 0))

lemma exists_premise(n: int)
  ensures (exists k: int :: n == 2 * k) ==> g(n) >= 0

lemma trivial(a: bool)
  ensures a ==> a
