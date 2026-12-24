// The trace formula does not see the signs of the character at the real
// places. Over Q(sqrt 3) (h = 1, h+ = 2) it gave the narrow class character eta
// the dimension of the trivial character in even weight, and returned 1/3 and
// 4/3 in odd weight, so CuspDimension failed with "Illegal coercion". (Odd
// weight also needed the elliptic terms; see trace_odd_weight.m.)
// Expected values are the dimensions of the chi-parts of the builtin spaces.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 3);
ZF := Integers(F);
assert ClassNumber(F) eq 1 and NarrowClassNumber(F) eq 2;
N := 1*ZF;
H := HeckeCharacterGroup(N, [1, 2]);
one := H!1;
eta := [c : c in Elements(H) | not IsTrivial(c)][1];
G := GradedRingOfHMFs(F, 30);
HMFTracePrecomputation(G, [N]);

// <weight, dim for one, dim for eta>
for t in [<2, 0, 0>, <3, 0, 0>, <4, 2, 0>, <5, 0, 1>, <6, 4, 0>] do
  k := [t[1], t[1]];
  // the trivial character uses the trace formula
  assert CuspDimension(HMFSpace(G, N, k, one)) eq t[2];
  assert CuspDimension(HMFSpace(G, N, k, eta)) eq t[3];
  // wrong signature: the trace of every Hecke operator is 0
  bad := IsEven(t[1]) select eta else one;
  assert Trace(HMFSpace(G, N, k, bad), 1*ZF) eq 0;
  if IsEven(t[1]) then
    // the same for the trace recursion behind CuspFormBasisViaTrace, and the
    // checker built on diamond operators
    assert TraceRecurse(HMFSpace(G, N, k, bad), 1*ZF, 1*ZF) eq 0;
    assert TraceChecker(HMFSpace(G, N, k, bad), 1*ZF) eq 0;
  end if;
end for;

// right signature in odd weight: the eta-parts have dimensions 0 and 1
assert Trace(HMFSpace(G, N, [3, 3], eta), 1*ZF) eq 0;
assert Trace(HMFSpace(G, N, [5, 5], eta), 1*ZF) eq 1;
