// CuspEigenformFromCoeffsAtPrimes failed with "No valid universe containing all
// elements" when the eigenvalue field is a relative extension of Q(zeta_d) and
// the character values lie in another cyclotomic field object, e.g. Q(zeta_3)
// for a character of order 6. The prime-power recursion multiplies an
// eigenvalue by chi(p) N(p)^(k-1).
//
// Q(sqrt 5), level (13), weight [2,2], characters of order 6: the newform of
// dimension 2 must get a q-expansion, and its coefficients must satisfy
// a(p^2) = a(p)^2 - chi(p) N(p) with chi(p) the eigenvalue of <p>.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - x - 1);
ZF := Integers(F);
N := 13*ZF;
k := [2, 2];
MQ := GradedRingOfHMFs(F, 100);
H := HeckeCharacterGroup(N, [1, 2]);
chi := [c : c in Elements(H) | Order(c) eq 6 and IsCompatibleWeight(c, k)][1];
Mn := NewSubspace(HilbertCuspForms(F, N, chi, k));
S := [S : S in NewformDecomposition(Mn) | Dimension(S) eq 2][1];
f := Eigenform(S);
K := HeckeEigenvalueField(S);
cf := AssociativeArray();
for p in PrimeIdeals(MQ) do
  cf[p] := HeckeEigenvalue(f, p);
end for;
g := CuspEigenformFromCoeffsAtPrimes(HMFSpace(MQ, N, k, chi), cf : coeff_ring := K);
Ka := AbsoluteField(K);
for p in [p : p in PrimeIdeals(MQ) | Norm(p)^2 le 100 and IsCoprime(p, N)] do
  ap := Ka!(K!Coefficient(g, p));
  // the eigenvalue of <p> on S, in the field of the Hecke matrices
  d := DiamondOperator(Mn, p)[1, 1];
  assert Ka!(K!Coefficient(g, p^2)) eq ap^2 - Ka!(K!d) * Norm(p);
end for;
