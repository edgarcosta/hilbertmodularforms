// test-time: ~70s
// HilbertCuspForms(F, N, chi, k) projects onto chi over a field of narrow
// class number > 1 with the indefinite method too, as it does with the
// definite one. Before, an indefinite space was returned whole: it also held
// the forms of every character with the same restriction to (Z_F/N)^*.

SetSeed(1);
R<x> := PolynomialRing(Rationals());

// The cubic field of discriminant 1957 has h = 2 and h+ = 4, and odd degree,
// so the indefinite method is the default. At level 1 in weight [2,2,2] two
// characters have the right signature, and each gets half of the space.
F := NumberField(x^3 - x^2 - 9*x + 10);
ZF := Integers(F);
assert ClassNumber(F) eq 2 and NarrowClassNumber(F) eq 4;
N := 1*ZF;
k := [2, 2, 2];
H := HeckeCharacterGroup(N, [1, 2, 3]);
chis := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, k)];
assert #chis eq 2;
Mfull := HilbertCuspForms(F, N, chis[1], k : Project := false);
assert not IsDefinite(Mfull) and Dimension(Mfull) eq 4;
Ss := [HilbertCuspForms(F, N, c, k) : c in chis];
assert [Dimension(S) : S in Ss] eq [2, 2];
L := [p : p in PrimesUpTo(20, F) | not IsNarrowlyPrincipal(p)][1];
f := CharacteristicPolynomial(HeckeOperator(Mfull, L));
assert f eq Parent(f)!&*[CharacteristicPolynomial(HeckeOperator(S, L)) : S in Ss];

// Q(sqrt 15) has h = 2 and h+ = 4. The new subspace of a projected space,
// computed with the indefinite algebra ramified at P and one real place,
// agrees with the definite method by Jacquet-Langlands.
F<w> := NumberField(x^2 - 15);
ZF := Integers(F);
P := Factorization(7*ZF)[1][1];
k := [2, 2];
Oind := MaximalOrder(QuaternionAlgebra(P, [InfinitePlaces(F)[2]]));
H := HeckeCharacterGroup(P, [1, 2]);
chis := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, k) and Conductor(c) eq 1*ZF];
L := PrimesUpTo(11, F)[1];
dims := [];
for c in chis do
  Si := NewSubspace(HilbertCuspForms(F, P, c, k) : QuaternionOrder := Oind);
  Sd := NewSubspace(HilbertCuspForms(F, P, c, k), P);
  assert not IsDefinite(Si) and Dimension(Si) eq Dimension(Sd);
  assert CharacteristicPolynomial(HeckeOperator(Si, L)) eq CharacteristicPolynomial(HeckeOperator(Sd, L));
  Append(~dims, Dimension(Si));
end for;
assert &+dims eq Dimension(NewSubspace(HilbertCuspForms(F, P, chis[1], k : Project := false) : QuaternionOrder := Oind));
assert #[d : d in dims | d gt 0] gt 1;
