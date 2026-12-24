// The definite Atkin-Lehner operator W_Q for a nontrivial nebentypus chi whose
// conductor is prime to Q. Away from Q its elements act like elements of
// Gamma_0(N/Q^e), and need the twist factor modulo N/Q^e; without it, W_Q
// did not commute with the Hecke operators for a quadratic chi and crashed for
// chi of order > 2. W_Q^2 is <Q> = chi(Q) up to the factor N(Q)^(k-2). W_P
// for P dividing the conductor does not preserve the space and is refused.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
// <d, p, q, order of chi, weight>
cases := [<17, 17, 2, 2, 2>, <13, 13, 3, 6, 3>];
for c in cases do
  d, p, q, ord, k := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  P := Factorization(p*ZF)[1][1];
  Q := Factorization(q*ZF)[1][1];
  N := P*Q;
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq ord and Conductor(c) eq P and IsCompatibleWeight(c, [k, k])][1];
  M := HilbertCuspForms(F, N, chi, [k, k]);
  assert Dimension(M) gt 0;
  W := AtkinLehnerOperator(M, Q);
  K := BaseRing(W);
  for R in [R : R in PrimesUpTo(30, F) | IsCoprime(R, N)][1..2] do
    T := HeckeOperator(M, R);
    assert W*T eq T*W;
  end for;
  psi := AssociatedPrimitiveCharacter(chi);
  assert W^2 eq Norm(Q)^(k-2) * K!psi(Q) * IdentityMatrix(K, Nrows(W));
  refused := false;
  try
    _ := AtkinLehnerOperator(M, P);
  catch e
    refused := true;
  end try;
  assert refused;
end for;
