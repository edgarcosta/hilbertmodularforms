// test-time: ~1s
// The trace formula weights each class group representative aa by chi of an
// ideal H[aa] in its class that is coprime to the level. H[aa] = q*aa with q
// from CoprimeRepresentative, which can have mixed signs; q*aa then lies in
// another narrow class than aa, and in odd weight chi can differ there by -1.
//
// Q(sqrt 15) has h = 2 and h+ = 4. At level P2 in weight [3,3] the two
// characters of the right signature have spaces of dimension 16 and 8, and the
// trace formula gave each the other's dimension.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 15);
ZF := Integers(F);
G := GradedRingOfHMFs(F, 20);
N := Factorization(2*ZF)[1][1];
k := [3, 3];
H := HeckeCharacterGroup(N, [1, 2]);
chis := [c : c in Elements(H) | Conductor(c) eq 1*ZF and IsGamma1EisensteinWeight(c, k)];
assert #chis eq 2;
dims := [];
for chi in chis do
  Mk := HMFSpace(G, N, k, chi);
  d := Dimension(HilbertCuspForms(Mk));
  assert Rationals()!Trace(Mk, 1*ZF) eq d;
  Append(~dims, d);
end for;
assert Sort(dims) eq [8, 16];
