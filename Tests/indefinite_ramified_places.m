// The indefinite method needs a quaternion algebra split at exactly one
// infinite place. With discriminant 1, quaternion_algebra ramified at the
// last two infinite places, which is right only in degree 3: in degree 5 it
// left three places split and HilbertCuspForms failed with "Invalid
// QuaternionOrder given". The algebra must now ramify at all infinite
// places but the first, in any degree.
//
// Over Q(zeta_11)^+ at a prime of norm 23 the Shimura curve has genus 1
// (signature (1; 11, 11)), and the level 1 space is 0, so the indefinite
// space has dimension 1 and equals its new subspace, computed definitely.

import "ModFrmHil/hackobj.m" : quaternion_algebra;

R<x> := PolynomialRing(Rationals());
for f in [x^3 - 3*x - 1, x^5 - x^4 - 4*x^3 + 3*x^2 + 3*x - 1] do
  F := NumberField(f);
  ZF := Integers(F);
  A := quaternion_algebra(F, false, 1*ZF);
  fin, inf := FactoredDiscriminant(A);
  assert IsEmpty(fin);
  assert inf eq InfinitePlaces(F)[2 .. Degree(F)];
end for;

F := NumberField(x^5 - x^4 - 4*x^3 + 3*x^2 + 3*x - 1);
ZF := Integers(F);
P := Factorization(23*ZF)[1][1];
assert Norm(P) eq 23;
M := HilbertCuspForms(F, P, [2, 2, 2, 2, 2]);
assert not IsDefinite(M);
assert Dimension(M) eq 1;
assert Dimension(NewSubspace(M)) eq 1;
