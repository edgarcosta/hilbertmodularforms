// NewSubspace of a definite space with a nebentypus of order > 2 outside
// parallel weight 2. Each call to hecke_matrix_field built a new copy of the
// Hecke matrix field, the StrongCoerceMatrix cache returned matrices over a
// copy built for another space, and the old level's Hecke polynomial was not
// coerced into this level's field; NewSubspace failed with "Arguments are not
// compatible" or "Illegal coercion".
//
// At level N = P*Q with chi of conductor P and Q prime, the oldspace is two
// copies of the level-P space.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 13);
ZF := Integers(F);
P := Factorization(13*ZF)[1][1];
Q := Factorization(3*ZF)[1][1];
N := P*Q;
H := HeckeCharacterGroup(N, [1, 2]);
chi := [c : c in Elements(H) | Order(c) eq 6 and Conductor(c) eq P and IsCompatibleWeight(c, [3, 3])][1];
M := HilbertCuspForms(F, N, chi, [3, 3]);
HP := HeckeCharacterGroup(P, [1, 2]);
chiP := [c : c in Elements(HP) | Extend(c, H) eq chi][1];
MP := HilbertCuspForms(F, P, chiP, [3, 3]);
assert Dimension(M) eq 18;
assert Dimension(MP) eq 4;
assert Dimension(NewSubspace(M)) eq 18 - 2*4;
