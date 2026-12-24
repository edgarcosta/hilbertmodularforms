// Diamond operators on the indefinite method. <J> moves the right ideal class
// of each component by J and acts on H^1 by a single coset, like the operator
// at infinity. They are compared with the definite method through
// Jacquet-Langlands: the characteristic polynomials of <P> agree, and so do
// the dimensions of the projections onto the characters with the same
// restriction to (Z_F/N)^*. Before, the indefinite method had no diamond
// operator, so it could not project onto a character over a field of class
// number > 1.
//
// Q(sqrt 15) has h = 2 and h+ = 4. Each case uses the algebra ramified at P
// and one real place, at the level P or P*Q.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 15);
ZF := Integers(F);
assert ClassNumber(F) eq 2 and NarrowClassNumber(F) eq 4;

// <P, Q (the rest of the level), weight, order of the character>.
// Weight [3, 3] checks the normalization by Norm(P)^CentralCharacter;
// the character of order 4 checks the field of the induced module.
cases := [<7, 1, [3, 3], 0>, <2, 5, [2, 2], 4>];
for t in cases do
  p, q, k, ord := Explode(t);
  P := Factorization(p*ZF)[1][1];
  Q := (q eq 1) select 1*ZF else Factorization(q*ZF)[1][1];
  N := P*Q;
  Oind := MaximalOrder(QuaternionAlgebra(P, [InfinitePlaces(F)[2]]));
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | IsGamma1EisensteinWeight(c, k)
               and (ord eq 0 or Order(c) eq ord) and Conductor(c) subset Q][1];
  M := HilbertCuspForms(F, N, chi, k : Project := false);
  Sdef := (Q eq 1*ZF) select NewSubspace(M) else NewSubspace(M, P);
  Sind := NewSubspace(HilbertCuspForms(F, N, chi, k : Project := false) : QuaternionOrder := Oind);
  assert Dimension(Sind) eq Dimension(Sdef) and Dimension(Sind) gt 0;

  for L in [L : L in PrimesUpTo(11, F) | IsCoprime(L, N)] do
    a := CharacteristicPolynomial(DiamondOperator(Sdef, L));
    b := CharacteristicPolynomial(DiamondOperator(Sind, L));
    assert a eq Parent(a)!b;
  end for;

  chi0 := DirichletRestriction(chi);
  same := [c : c in Elements(H) | DirichletRestriction(c) eq chi0];
  dims := [Dimension(HeckeCharacterSubspace(Sind, c)) : c in same];
  assert dims eq [Dimension(HeckeCharacterSubspace(Sdef, c)) : c in same];
  assert &+dims eq Dimension(Sind) and #[d : d in dims | d gt 0] gt 1;
end for;
