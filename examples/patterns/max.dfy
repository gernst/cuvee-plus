// dafny /compile:0 /proverLog:max-@PROC@.smt2 /normalizeNames:0 /emitDebugInformation:1 max.dfy
// the maximum of an array with a wrong invariant (a[k] < m instead of a[k] <= m): Dafny reports that it might not be
// maintained, and z3 answers unknown to the query of Impl$$_module.__default.Max; the queries max-*.smt2 have the
// command line of Cuvée added as their first line, their outputs are those of ./Cuvee.sh -prove -rules -print dfy
// (no test runs them)
method Max(a: array<int>) returns (m: int)
  requires a.Length > 0
  ensures forall k :: 0 <= k < a.Length ==> a[k] <= m
{
  m := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall k :: 0 <= k < i ==> a[k] < m
  {
    if a[i] > m { m := a[i]; }
    i := i + 1;
  }
}
