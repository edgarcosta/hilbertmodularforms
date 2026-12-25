// test-time: ~10s
// The nebentypus convention for characters of order > 2 over Q(sqrt5): the
// forms in the space with character chi must have character chi, consistently
// with EisensteinBasis. The definite method used to twist by chi^-1, so its
// eigenvalues were those of a conj(chi)-form, while the q-expansions extend them
// with chi in the prime-power recursion; the resulting series were not modular.
//
// Witness: level (7), weight [2,2], chi cubic of conductor (7), dim S = 1.
// If f has character chi then f * E(chi^-1) is in M_(4,4)((7)) and f^3 is in
// M_(6,6)((7)); with the wrong convention neither holds.
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-x-1);
ZF := Integers(F);
M := GradedRingOfHMFs(F, 60);
N := 7*ZF;

// is g (whatever space it is filed under) in the span of the basis T of Mk?
function inspan(g, Mk, T)
  K := Parent(Coefficients(g)[1*ZF][IdealToRep(M, 1*ZF)]);
  h := HMF(Mk, Coefficients(g) : coeff_ring := K);
  r := #T - #LinearDependence(T);
  return #T + 1 - #LinearDependence(T cat [h]) eq r;
end function;

M44 := HMFSpace(M, N, [4,4]);
T44 := Basis(M44);
M66 := HMFSpace(M, N, [6,6]);
T66 := Basis(M66);

chis := [c : c in Elements(HeckeCharacterGroup(N, [1,2])) | Order(c) eq 3];
assert #chis eq 2;
for chi in chis do
  S := CuspFormBasis(HMFSpace(M, N, [2,2], chi));
  assert #S eq 1;
  f := S[1];
  Einv := EisensteinBasis(HMFSpace(M, N, [2,2], chi^-1));
  assert #Einv gt 0;
  assert &and[inspan(f*E, M44, T44) : E in Einv];
  assert inspan(f*f*f, M66, T66);

  // the eigenvalues of HilbertCuspForms(F, N, chi, k), extended with chi
  g := Eigenform(NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, chi, [2,2])))[1]);
  K := Parent(HeckeEigenvalue(g, 2*ZF));
  coeffs := AssociativeArray();
  for p in PrimeIdeals(M) do
    coeffs[p] := HeckeEigenvalue(g, p);
  end for;
  h := CuspEigenformFromCoeffsAtPrimes(HMFSpace(M, N, [2,2], chi), coeffs : coeff_ring := K);
  assert inspan(h*h*h, M66, T66);
  assert &and[inspan(h*E, M44, T44) : E in Einv];
end for;
