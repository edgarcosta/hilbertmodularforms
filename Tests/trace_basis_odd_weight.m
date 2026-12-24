// test-time: ~7s
// CuspFormBasisViaTrace in odd weight. The trace forms are built from
// TraceRecurse, the trace of T(m)*T(n). It replaced each ideal c*aa by its class
// representative bb, dropping the diamond operator at the principal ideal
// (c*aa)/bb. That operator acts by chi, which on principal ideals only sees
// signs: 1 in even weight, but -1 at some ideals in odd weight. So T(P)^2 had
// the wrong trace at every prime P with chi(P) = -1, and the trace forms did
// not span the space.

SetSeed(1);
eqQ := func<a, b | Rationals()!a eq Rationals()!b>;
function samespan(A, B)
  return #A eq #B and (#A eq 0 or #Basis(A cat B) eq #A);
end function;
R<x> := PolynomialRing(Rationals());

// <d, level, weight>: Q(sqrt 7) and Q(sqrt 3) have h = 1 and h+ = 2.
for c in [<7, 1, 3>, <7, 3, 3>, <3, 1, 5>] do
  d, n, k := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  G := GradedRingOfHMFs(F, 60);
  N := n eq 1 select 1*ZF else Factorization(n*ZF)[1][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, [k, k]) and Conductor(c) eq 1*ZF][1];
  Mk := HMFSpace(G, N, [k, k], chi);

  if n eq 1 then
    M := HilbertCuspForms(Mk);
    for P in [P : P in PrimesUpTo(20, F) | IsCoprime(P, N)] do
      T := HeckeOperator(M, P);
      assert eqQ(TraceRecurse(Mk, P, P), Trace(T^2));
    end for;
  end if;

  assert samespan(CuspFormBasisViaTrace(Mk), CuspFormBasis(Mk));
end for;
