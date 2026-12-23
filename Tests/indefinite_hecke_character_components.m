// Indefinite Hecke operators with a character of order 4 over a field of
// narrow class number 4. The operator at a prime outside the trivial narrow
// class maps each component to another. Its twisted action took the coset
// representatives of one group on both sides; those of the two groups agree
// on P^1(Z_F/N) but differ mod N by upper triangular matrices, so the
// character was off by its values on their diagonal. The image of a cocycle
// was no cocycle, and HeckeOperator failed with "Element is not in the domain
// of the map". The trivial character and characters of trivial finite part
// do not see the difference.
//
// Q(sqrt 15), level P2*P5, a character of order 4 and conductor P5, the
// algebra ramified at P2 and one real place, compared with the definite
// method by Jacquet-Langlands.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 15);
ZF := Integers(F);
assert NarrowClassNumber(F) eq 4;
P := Factorization(2*ZF)[1][1];
Q := Factorization(5*ZF)[1][1];
N := P*Q;
H := HeckeCharacterGroup(N, [1, 2]);
chi := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, [2, 2])
             and Order(c) eq 4 and Conductor(c) subset Q][1];
Oind := MaximalOrder(QuaternionAlgebra(P, [InfinitePlaces(F)[2]]));
Sdef := NewSubspace(HilbertCuspForms(F, N, chi, [2, 2]), P);
Sind := NewSubspace(HilbertCuspForms(F, N, chi, [2, 2]) : QuaternionOrder := Oind);
assert Dimension(Sind) eq Dimension(Sdef) and Dimension(Sind) gt 0;

Cl, mCl := NarrowClassGroup(ZF);
Ls := [L : L in PrimesUpTo(11, F) | IsCoprime(L, N)];
assert exists{L : L in Ls | not IsNarrowlyPrincipal(L)};
for L in Ls do
  a := CharacteristicPolynomial(HeckeOperator(Sdef, L));
  b := CharacteristicPolynomial(HeckeOperator(Sind, L));
  assert a eq Parent(a)!b;
end for;
