// Over the quintic field of discriminant 81509, 2 = P2 * P16 with Norm(P16) = 16,
// and the right ideal class representatives are supported on P2. Magma's
// Neighbors, which precompute_tps reaches through ElementsOfNorm, failed at P16
// with "assert min_val eq 0" in package/Algebra/AlgAss/ideals.m on those ideals,
// for every seed tried with Magma 2.30-1, in the newform decomposition at
// level 47.3. 2 is unramified in F.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^5 - x^4 - 5*x^3 + 3*x^2 + 5*x - 2);
ZF := Integers(F);
N := ideal<ZF | w^3 - w^2 - 2*w - 1>;
assert Norm(N) eq 47;
SetSeed(1);
S := NewSubspace(HilbertCuspForms(F, N, [2, 2, 2, 2, 2]));
NF := NewformDecomposition(S);
assert [Dimension(X) : X in NF] eq [1, 1, 1, 1, 7, 22];
