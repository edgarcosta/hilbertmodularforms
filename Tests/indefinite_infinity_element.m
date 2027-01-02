// The Hecke matrix at infinity has a slow path, taken when the element of
// negative norm is not coprime to the ideal classes, and it returned no
// element while HeckeMatrix2 records its norm. Building the indefinite space
// failed with "Variable 'lambda' has not been initialized".
//
// Q(sqrt 3), level P13, weight [4,4], algebra ramified at P13 and one real
// place: the indefinite new space must match the definite one.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 3);
ZF := Integers(F);
pp := Factorization(13*ZF)[1][1];
Oind := MaximalOrder(QuaternionAlgebra(pp, [InfinitePlaces(F)[2]]));
Sdef := NewSubspace(HilbertCuspForms(F, pp, [4, 4]));
Sind := NewSubspace(HilbertCuspForms(F, pp, [4, 4]) : QuaternionOrder := Oind);
assert Dimension(Sind) eq 8 and Dimension(Sdef) eq 8;
for Q in [Q : Q in PrimesUpTo(5, F) | IsCoprime(Q, pp)] do
  a := CharacteristicPolynomial(HeckeOperator(Sdef, Q));
  b := CharacteristicPolynomial(HeckeOperator(Sind, Q));
  assert a eq Parent(a)!b;
end for;
