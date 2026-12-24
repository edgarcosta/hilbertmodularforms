// The trace formula in odd parallel weight. The weight factor Norm(D_{k-2}) of
// each elliptic term was read off WeightFactor, the generating series used by
// HilbertSeriesCusp, which keeps only even k: every elliptic term vanished and
// the trace was the constant term alone (Q(sqrt 7), level 1, weight [3,3]: 4/3
// instead of 3). The constant term was also scaled by Norm(m)^(k div 2 - 1)
// instead of Norm(m)^((k-2)/2).
// Expected values are traces on the builtin spaces, which hold only the
// characters of the right signature (here a single character, as h = 1).

R<x> := PolynomialRing(Rationals());
// the traces here are rational, but live in different fields
eqQ := func<a, b | Rationals()!a eq Rationals()!b>;
for t in [<7, 3>, <7, 5>, <3, 7>] do
  d, k := Explode(t);
  F<w> := NumberField(x^2 - d);
  ZF := Integers(F);
  assert ClassNumber(F) eq 1;
  G := GradedRingOfHMFs(F, 100);
  H := HeckeCharacterGroup(1*ZF, [1, 2]);
  chi := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, [k, k])];
  assert #chi eq 1;
  chi := chi[1];
  Mk := HMFSpace(G, 1*ZF, [k, k], chi);
  M := HilbertCuspForms(F, 1*ZF, chi, [k, k]);
  assert eqQ(Trace(Mk, 1*ZF), Dimension(M)) and Dimension(M) gt 0;
  // T(p) and T(p^2), whose constant term is scaled by Norm(p)^(k-2)
  for P in [P : P in PrimesUpTo(13, F)][1..3] do
    T := HeckeOperator(M, P);
    assert eqQ(Trace(Mk, P), Trace(T));
    assert eqQ(Trace(Mk, P^2), Trace(T^2) - Norm(P)^(k-1) * Trace(DiamondOperator(M, P)));
  end for;
end for;

// The constant term's character value must not vanish when its ideal shares a
// prime with the level: over Q(sqrt 10) at level 2 the class representative
// p_2 gives the ideal (sqrt 10). Stored value from Tests/traces.m.
F := QuadraticField(10); ZF := Integers(F);
assert Trace(HMFSpace(GradedRingOfHMFs(F, 50), 2*ZF, [2,2]), 5*ZF) eq 18;
