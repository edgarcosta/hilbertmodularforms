// NewSubspace of a definite space in odd weight with a character of order 4.
// The new space is cut out over hecke_matrix_field, the compositum of the
// weight base field and Q(zeta_4). get_compositum_field built a new Compositum
// on each call, and Magma does not identify isomorphic fields built
// separately, so the new subspaces from the Hecke action and the ambient
// vector space lay over distinct copies of the field, and NewSubspace failed
// with "Arguments are not compatible".
//
// Q(sqrt 34) (narrow class group of order 4), level P3, weight [3,3], a
// character of the narrow class group of order 4. The level is prime and the
// character has conductor 1, so the new space is the full space minus two
// copies of the level-one space.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 34);
ZF := Integers(F);
P := Factorization(3*ZF)[1][1];
H := HeckeCharacterGroup(P, [1, 2]);
chi := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, [3, 3])][1];
assert Order(chi) eq 4 and Conductor(chi) eq 1*ZF;
M := HilbertCuspForms(F, P, chi, [3, 3]);
M1 := HilbertCuspForms(F, 1*ZF, Restrict(chi, HeckeCharacterGroup(1*ZF, [1, 2])), [3, 3]);
assert Dimension(NewSubspace(M)) eq Dimension(M) - 2*Dimension(M1);
assert Dimension(NewSubspace(M)) gt 0;
