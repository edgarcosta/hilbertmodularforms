// test-time: ~5s
// Over a field of narrow class number > 1, HilbertCuspForms(F, N, chi, k)
// returns the projection onto chi of the space computed from the restriction
// of chi to (Z_F/N)^*. That full space is cached and shared by the characters
// with the same restriction, so the second one reuses its Hecke and diamond
// operators. Project := false gives the full space.
import "ModFrmHil/hackobj.m" : TopAmbient;

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-10);
ZF := Integers(F);
assert NarrowClassNumber(F) eq 2;
N := Factorization(3*ZF)[1][1] * Factorization(13*ZF)[1][1];
k := [2,2];
H := HeckeCharacterGroup(N, [1,2]);
one := H!1;
eta := [c : c in Elements(H) | Order(c) eq 2 and Conductor(c) eq 1*ZF][1];

S1 := HilbertCuspForms(F, N, one, k);
Seta := HilbertCuspForms(F, N, eta, k);
Mfull := HilbertCuspForms(F, N, eta, k : Project := false);
assert Dimension(S1) eq 32 and Dimension(Seta) eq 34;
assert Dimension(Mfull) eq Dimension(S1) + Dimension(Seta);
assert IsIdentical(TopAmbient(S1), TopAmbient(Seta));
assert not IsIdentical(TopAmbient(Mfull), TopAmbient(S1));

// the projection is idempotent, and is what HeckeCharacterSubspace gives
assert Dimension(HeckeCharacterSubspace(Seta, eta)) eq Dimension(Seta);
assert Dimension(HeckeCharacterSubspace(Seta, one)) eq 0;
P := Factorization(7*ZF)[1][1];
assert CharacteristicPolynomial(HeckeOperator(Seta, P))
    eq CharacteristicPolynomial(HeckeOperator(HeckeCharacterSubspace(Mfull, eta), P));

// new subspaces and newforms of the projected space
for c in [<one, S1>, <eta, Seta>] do
  chi, S := Explode(c);
  NS := NewSubspace(S);
  assert Dimension(NS) eq Dimension(HeckeCharacterSubspace(NewSubspace(HilbertCuspForms(F, N, chi, k : Project := false)), chi));
  assert &+[Integers() | Dimension(f) : f in NewformDecomposition(NS)] eq Dimension(NS);
end for;
