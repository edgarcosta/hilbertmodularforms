// The invariant spaces of the definite method must embed the weight base field
// into the Hecke matrix field the same way as the Hecke matrices do. For a
// nebentypus of order > 2 the two fields differ, and Magma's automatic coercion
// can pick another embedding than StrongCoerce: over Q(sqrt 17) at P17 with a
// character of order 4 in weight [4,4], no two Hecke operators commuted and the
// trace of T at a prime of norm 13 was not in Q(i), the field of chi.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 17);
ZF := Integers(F);
N := Factorization(17*ZF)[1][1];
H := HeckeCharacterGroup(N, [1, 2]);
chi := [c : c in Elements(H) | Order(c) eq 4 and IsCompatibleWeight(c, [4, 4])][1];
M := HilbertCuspForms(F, N, chi, [4, 4]);
assert Dimension(M) eq 28;
Ps := [P : P in PrimesUpTo(40, F) | IsCoprime(P, N)][1..4];
assert [Norm(P) : P in Ps] eq [2, 2, 9, 13];
Ts := [HeckeOperator(M, P) : P in Ps];
for i, j in [1..#Ts] do
  if i lt j then
    assert Ts[i]*Ts[j] eq Ts[j]*Ts[i];
  end if;
end for;
// traces of T and of T^2 lie in Q(i)
for T in Ts do
  assert Degree(MinimalPolynomial(Trace(T))) le 2;
  assert Degree(MinimalPolynomial(Trace(T^2))) le 2;
end for;
