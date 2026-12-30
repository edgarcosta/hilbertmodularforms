// Over the cubic field of discriminant 321, 3 = P * P'^2. Magma's Neighbors,
// which precompute_tps reaches through ElementsOfNorm, can fail at P' with
// "assert min_val eq 0" in package/Algebra/AlgAss/ideals.m, depending on the
// right ideal class representatives, which are random. With most seeds the Hecke
// eigenvalues at P' of the level 239.1 newforms failed this way.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^3 - x^2 - 4*x + 1);
ZF := Integers(F);
N := ideal<ZF | w^2 + 5*w + 2>;
Pr := ideal<ZF | 3 + w - w^2>;
assert Norm(Pr) eq 3 and RamificationDegree(Pr) eq 2;
for seed in [1, 2, 3] do
  SetSeed(seed);
  S := NewSubspace(HilbertCuspForms(F, N, [2, 2, 2]));
  NF := NewformDecomposition(S);
  ev := [* HeckeEigenvalue(Eigenform(X), Pr) : X in NF *];
  chi := CharacteristicPolynomial(HeckeOperator(S, Pr));
  for a in ev do assert Evaluate(chi, a) eq 0; end for;
end for;
