// ./Cuvee.sh -no-unicode examples/boogie/printing/no_unicode.bpl
// printed without unicode: indices after $ (x$0 for x₀), butlast(S) for ⌊S⌋ also in the histories butlast(S).i of
// several accumulators, with the declarations of teq.dfy that they need, and the tuple of the state;
// no roundtrip test for -no-unicode (the folder printing is in none), as in Dafny
data tuple₂<a₀, a₁> = tuple₂(tuple₂_0: a₀, tuple₂_1: a₁);

type Trace<a₀>;

type List<a₀>;

function butlast<a₀>(x₀: Trace<a₀>): List<a₀>;

function current<a₀>(x₀: Trace<a₀>): a₀;

function swap(K: List<int>, S: Trace<tuple₂<int, bool>>, T: Trace<int>): bool {
  S == trace(0, true, for K do x₀, b₀, k₀ :: case b₀ => x₀ + k₀ case !b₀ => x₀, !b₀)
    ==> 0 <= current(S).0
      && all(for K, ⌊S⌋.0, ⌊S⌋.1, ⌊T⌋ check k₀, y₀, c₀, t₀ :: c₀ || 0 <= y₀ + t₀)
}
