// DiamondOperator(M, J) for J not coprime to the level replaces J by y*J with
// y from CoprimeRepresentative. That y can have mixed signs, and over a field
// with no unit of norm -1 then y*J lies in the other narrow class: over
// Q(sqrt 3) at level P3 = (sqrt 3), <P3> came out as +1 where it is -1.
//
// <J> must agree with <P> for a prime P coprime to the level in the narrow
// class of J. The spaces use the narrow class character, of conductor 1, so the
// diamond operators depend only on narrow classes.

R<x> := PolynomialRing(Rationals());
for dp in [<3, 3, 3>, <3, 2, 5>, <7, 2, 3>, <7, 3, 3>] do
  d, p, k := Explode(dp);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  Cl, m := NarrowClassGroup(ZF);
  assert #Cl eq 2 and ClassNumber(F) eq 1;
  N := Factorization(p*ZF)[1][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  eta := [c : c in Elements(H) | not IsTrivial(c)][1];
  assert Conductor(eta) eq 1*ZF;
  M := HilbertCuspForms(F, N, eta, [k, k]);
  assert Dimension(M) gt 0;
  P := [Q : Q in PrimesUpTo(60, F) | IsCoprime(Q, N) and Q @@ m eq N @@ m][1];
  assert DiamondOperator(M, N) eq DiamondOperator(M, P);
end for;
