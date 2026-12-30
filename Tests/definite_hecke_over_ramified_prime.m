// Over the quintic field of discriminant 161121, the right ideal class
// representatives are supported on a prime of norm 3, and the prime P of norm 9
// lies over 3 too. Magma's Neighbors, which precompute_tps reaches
// through ElementsOfNorm, can still fail at P with "assert min_val eq 0" or
// "No solution exists" in package/Algebra/AlgAss/ideals.m, depending on the
// right ideal class representatives, which are random. With Magma 2.30-1 the
// seeds below failed this way in the newform decomposition at level 17.1.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^5 - x^4 - 6*x^3 + 3*x^2 + 5*x + 1);
ZF := Integers(F);
N := ideal<ZF | -2*w^4 + 2*w^3 + 11*w^2 - 7*w - 6>;
assert Norm(N) eq 17;
for seed in [5, 7] do
  SetSeed(seed);
  S := NewSubspace(HilbertCuspForms(F, N, [2, 2, 2, 2, 2]));
  NF := NewformDecomposition(S);
  assert [Dimension(X) : X in NF] eq [1, 2, 12, 16];
end for;
