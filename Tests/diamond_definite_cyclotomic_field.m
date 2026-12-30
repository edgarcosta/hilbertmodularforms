// The definite diamond operator must be built over the field of the big Hecke
// matrices. For a nebentypus of order d > 2 the twist factors lie in Q(zeta_d),
// which the weight base field misses (it is Q in parallel weight 2), and
// DiamondOperator failed with "Sequence mutation failed".
//
// Over Q(sqrt 10) (narrow class number 2) at a prime level P with a character
// chi of order d, <J> for a prime J must commute with the Hecke operators and
// have eigenvalues chi(J) * eta(J), with eta the narrow class character:
// +-chi(J) for J in the nontrivial narrow class, chi(J) for J totally
// positively principal.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 10);
ZF := Integers(F);
assert NarrowClassNumber(F) eq 2;

for pd in [<13, 4>, <11, 5>] do
  p, d := Explode(pd);
  N := Factorization(p*ZF)[1][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq d and IsCompatibleWeight(c, [2, 2])][1];
  M := HilbertCuspForms(F, N, chi, [2, 2]);
  assert Dimension(M) gt 0;
  T := HeckeOperator(M, Factorization(37*ZF)[1][1]);
  K := BaseRing(T);
  for q in [3, 7] do
    J := Factorization(q*ZF)[1][1];
    D := DiamondOperator(M, J);
    assert D*T eq T*D;
    c := K!chi(J);
    m := MinimalPolynomial(D);
    if IsNarrowlyPrincipal(J) then
      assert m eq Parent(m).1 - c;
    else
      assert m eq (Parent(m).1 - c)*(Parent(m).1 + c);
    end if;
  end for;
end for;

// Outside parallel weight 2 the blocks come from the weight representation,
// which lives over the weight base field. They must be coerced into the Hecke
// matrix field compatibly with the twist factors, as the Hecke operator does;
// before, DiamondOperator failed with "Arguments are not compatible". Over
// Q(sqrt 13) (narrow class number 1) at P13, <J> is chi(J) times the identity,
// for characters of order 6 in weight [3,3] and order 3 in weight [4,4].
// The value chi(J) enters K by StrongCoerce, as the twist factors do; Magma's
// plain coercion K!chi(J) can pick a different embedding of Q(zeta_d) in K.
F := NumberField(x^2 - 13);
ZF := Integers(F);
assert NarrowClassNumber(F) eq 1;
N := Factorization(13*ZF)[1][1];
H := HeckeCharacterGroup(N, [1, 2]);
for dk in [<6, 3>, <3, 4>] do
  d, k := Explode(dk);
  chi := [c : c in Elements(H) | Order(c) eq d and IsCompatibleWeight(c, [k, k])][1];
  M := HilbertCuspForms(F, N, chi, [k, k]);
  assert Dimension(M) gt 0;
  T := HeckeOperator(M, Factorization(17*ZF)[1][1]);
  K := BaseRing(T);
  for q in [3, 23] do
    J := Factorization(q*ZF)[1][1];
    D := DiamondOperator(M, J);
    assert D*T eq T*D;
    assert D eq StrongCoerce(K, chi(J)) * IdentityMatrix(K, Nrows(D));
  end for;
end for;
