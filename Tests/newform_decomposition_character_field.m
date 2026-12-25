// NewformDecomposition of a definite space with a character of order > 2
// failed "assert BaseRing(t) eq K": hecke_matrix_field built a fresh
// Compositum of the weight field and Q(zeta_d) on each call, which Magma does
// not identify with the field the Hecke matrices were built over.
//
// The pieces must have the expected dimensions, and the characteristic
// polynomials of T_p on them must multiply to that on the new subspace.

R<x> := PolynomialRing(Rationals());
for data in [<13, 13, 6, [3, 3], [2, 2]>, <13, 13, 3, [4, 4], [1, 1, 1, 2, 6]>,
             <5, 11, 10, [3, 3], [1, 4, 5]>] do
  D, n, d, k, dims := Explode(data);
  F := NumberField(x^2 - D);
  ZF := Integers(F);
  N := (D eq 5) select n*ZF else Factorization(n*ZF)[1][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq d and IsCompatibleWeight(c, k)][1];
  M := NewSubspace(HilbertCuspForms(F, N, chi, k));
  NF := NewformDecomposition(M);
  assert Sort([Dimension(S) : S in NF]) eq dims;
  p := Factorization(29*ZF)[1][1];
  f := CharacteristicPolynomial(HeckeOperator(M, p));
  K := BaseRing(f);
  g := &*[ChangeRing(CharacteristicPolynomial(HeckeOperator(S, p)), K) : S in NF];
  assert f eq g;
end for;
