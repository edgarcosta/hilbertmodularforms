// The indefinite method failed for a nontrivial character whose space has the
// level divisible by the discriminant of the quaternion algebra. HeckeMatrix2
// works at N = level / discriminant and asserted that chi lies in the character
// group of N, but chi comes from the character group of the full level. With
// that fixed, operator() read an unassigned p_reps when HeckeMatrix2 found no
// norm-p elements.
//
// Q(sqrt 10), level P3, weight [4,4], the narrow class character eta (conductor
// 1), and an algebra ramified at P3 and one real place: the indefinite new
// space must match the definite one, as Jacquet-Langlands requires.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 10);
ZF := Integers(F);
pp := Factorization(3*ZF)[1][1];
Oind := MaximalOrder(QuaternionAlgebra(pp, [InfinitePlaces(F)[2]]));
H := HeckeCharacterGroup(pp, [1, 2]);
eta := [c : c in Elements(H) | Order(c) eq 2 and Conductor(c) eq 1*ZF][1];
Sdef := NewSubspace(HilbertCuspForms(F, pp, eta, [4, 4]));
Sind := NewSubspace(HilbertCuspForms(F, pp, eta, [4, 4]) : QuaternionOrder := Oind);
// HilbertCuspForms projects onto eta: 10 of the 18 dimensions of the whole
// new space, which has the forms of the trivial character too.
assert Dimension(Sind) eq 10 and Dimension(Sdef) eq 10;
Mfull := HilbertCuspForms(F, pp, eta, [4, 4] : Project := false);
assert Dimension(NewSubspace(Mfull)) eq 18;
assert Dimension(NewSubspace(Mfull : QuaternionOrder := Oind)) eq 18;
for Q in [Q : Q in PrimesUpTo(13, F) | IsCoprime(Q, pp)] do
  a := CharacteristicPolynomial(HeckeOperator(Sdef, Q));
  b := CharacteristicPolynomial(HeckeOperator(Sind, Q));
  assert a eq Parent(a)!b;
end for;
