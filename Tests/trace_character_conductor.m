// test-time: ~10s
// The trace formula for a character chi of conductor > 1: each optimal
// embedding of x^2 - t*x + n into the Eichler orders of the level is weighted by
// chi at the image of x mod the level (CharacterEmbeddingNumberOverUnitIndex),
// as in Cohen's formula over Q; and the weight-2 Eisenstein correction, which
// belongs to characters of conductor 1, is dropped. Before, Trace refused such
// characters. So far quadratic characters over fields of narrow class number 1,
// at T(mm) with mm coprime to the level, are supported.
//
// Each case compares the traces of T(1), T(P) and T(P^2) with the definite
// method: Q(sqrt 5) at (sqrt 5) in weight 5 (odd weight, conductor = level),
// Q(sqrt 29) at a level of norm 20 with conductor of norm 5 in weight 2, and
// Q(sqrt 5) at a prime of norm 29 in weight 4.

SetSeed(1);
eqQ := func<a, b | Rationals()!a eq Rationals()!b>;
R<x> := PolynomialRing(Rationals());
cases := [<5, 5, 5, 5, 2>, <29, 20, 5, 2, 6>, <5, 29, 29, 4, 4>];
for c in cases do
  d, nN, nf, k, dim := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  assert NarrowClassNumber(F) eq 1;
  G := GradedRingOfHMFs(F, 20);
  N := [I : I in IdealsUpTo(nN, F) | Norm(I) eq nN][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq 2 and Norm(Conductor(c)) eq nf
                                 and IsGamma1EisensteinWeight(c, [k, k])][1];
  Mk := HMFSpace(G, N, [k, k], chi);
  M := HilbertCuspForms(F, N, chi, [k, k]);
  assert Dimension(M) eq dim;
  assert eqQ(Trace(Mk, 1*ZF), dim);
  for P in [P : P in PrimesUpTo(20, F) | IsCoprime(P, N)][1..2] do
    T := HeckeOperator(M, P);
    assert eqQ(Trace(Mk, P), Trace(T));
    assert eqQ(Trace(Mk, P^2), Trace(T^2) - Norm(P)^(k-1) * Trace(DiamondOperator(M, P)));
  end for;
end for;
