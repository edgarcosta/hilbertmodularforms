// HeckeCharacterSubspace on the indefinite method. The space for chi is the sum
// of the parts for the characters with the same restriction to (Z_F/N)^* and
// the signature of the weight, which differ by characters of the wide class
// group. With class number 1 it is the part of chi, so the projection needs no
// diamond operator (the indefinite method has none). It used to fail with
// "Variable 'Tp_big' has not been initialized".
//
// Q(sqrt 3) (h = 1, h+ = 2), level P13, algebra ramified at P13 and one real
// place. Building the indefinite space failed with "Variable 'lambda' has not
// been initialized" in the Hecke matrix at infinity, whose slow path returned
// no element of negative norm.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 3);
ZF := Integers(F);
assert ClassNumber(F) eq 1 and NarrowClassNumber(F) eq 2;
pp := Factorization(13*ZF)[1][1];
Oind := MaximalOrder(QuaternionAlgebra(pp, [InfinitePlaces(F)[2]]));
H := HeckeCharacterGroup(pp, [1, 2]);
one := H!1;
eta := [c : c in Elements(H) | not IsTrivial(c) and Conductor(c) eq 1*ZF][1];

// <weight, the character of the right signature, the other one>
for t in [<[4, 4], one, eta>, <[3, 3], eta, one>] do
  k, good, bad := Explode(t);
  Sdef := NewSubspace(HilbertCuspForms(F, pp, good, k));
  Sind := NewSubspace(HilbertCuspForms(F, pp, good, k) : QuaternionOrder := Oind);
  assert Dimension(Sind) eq Dimension(Sdef) and Dimension(Sind) gt 0;
  assert Dimension(HeckeCharacterSubspace(Sind, good)) eq Dimension(Sind);
  assert Dimension(HeckeCharacterSubspace(Sind, bad)) eq 0;
  assert Dimension(HeckeCharacterSubspace(Sdef, good)) eq Dimension(Sdef);
  for Q in [Q : Q in PrimesUpTo(5, F) | IsCoprime(Q, pp)] do
    a := CharacteristicPolynomial(HeckeOperator(Sdef, Q));
    b := CharacteristicPolynomial(HeckeOperator(Sind, Q));
    assert a eq Parent(a)!b;
  end for;
end for;
