// The Hecke matrices embed the character values in the Hecke matrix field K
// by StrongCoerce. Magma's plain coercion K!chi(J) must give the same element,
// so that a user can compare an operator with chi(J) directly. Over Q(sqrt5)
// in weight [2,4] with a character of order 5, and over Q(sqrt13) in weight
// [3,3] with a character of order 6, K is the compositum of the weight field
// and Q(zeta_d), and Compositum embedded Q(zeta_d) differently.

R<x> := PolynomialRing(Rationals());
for data in [<5, 3, 5, [2, 4], 11>, <13, 1, 6, [3, 3], 3>] do
  D, e, d, k, q := Explode(data);
  F := NumberField(x^2 - D);
  ZF := Integers(F);
  N := (D eq 5) select (F.1*ZF)^e else Factorization(D*ZF)[1][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq d and IsCompatibleWeight(c, k)][1];
  M := HilbertCuspForms(F, N, chi, k);
  assert Dimension(M) gt 0;
  K := BaseRing(HeckeOperator(M, Factorization(q*ZF)[1][1]));
  J := Factorization(q*ZF)[1][1];
  assert IsNarrowlyPrincipal(J);
  for E in [Parent(chi(J)), CyclotomicField(d)] do
    assert K!E.1 eq StrongCoerce(K, E.1);
  end for;
  Dia := DiamondOperator(M, J);
  assert Dia eq K!chi(J) * IdentityMatrix(K, Nrows(Dia));
end for;
