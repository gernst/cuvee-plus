// ./Cuvee.sh -no-unicode examples/dafny/printing/no_unicode.dfy
// printed without unicode: indices after $ (x$0 for x₀), butlast(S) for ⌊S⌋ also in the histories butlast(S).i of
// several accumulators, and omega$3 for the placeholder ω₃, with the declarations of teq.dfy that they need;
// no roundtrip test for -no-unicode (the folder printing is in none): the parsers do not read omega back
type Trace<a₀>
type List<a₀>
function butlast<a₀>(x₀: Trace<a₀>): List<a₀>
function current<a₀>(x₀: Trace<a₀>): a₀

function first<a₀, a₁>(p₀: (a₀, a₁)): a₀ { p₀.0 }

lemma swap(K: List<int>, S: Trace<(int, bool)>, T: Trace<int>)
  requires S == trace(0, true, for K do x₀, b₀, k₀ :: case b₀ => x₀ + k₀ case !b₀ => x₀, !b₀)
  ensures 0 <= current(S).0
  ensures invs(for K, butlast(S).0, butlast(S).1, butlast(T) check k₀, y₀, c₀, t₀ :: c₀ || 0 <= y₀ + t₀)

goal forall x₁: int :: ω₃(x₁) ==> next ω₃(x₁)
