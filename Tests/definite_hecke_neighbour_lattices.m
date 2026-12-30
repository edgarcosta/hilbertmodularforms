// Definite Hecke eigenvalues at large primes, where precompute_tps lists
// the P-neighbours of each colon ideal as lattices instead of calling
// ElementsOfNorm. Expected values were computed with ElementsOfNorm.
// Field 3.3.361.1, level (5) of norm 125, cuspidal new dimension 32.
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^3 - x^2 - 6*x + 7);
ZF := Integers(F);
N := 5*ZF;
M := HilbertCuspForms(F, N);
dec := NewformDecomposition(NewSubspace(M));
assert [Dimension(D) : D in dec] eq [1, 1, 1, 1, 3, 3, 3, 3, 4, 12];
rational := [* Eigenform(D) : D in dec | Dimension(D) eq 1 *];
quartic := Eigenform([D : D in dec | Dimension(D) eq 4][1]);

expected := [* <83, {* -18, 4, 12, 14 *}, x^4 - x^3 - 62*x^2 + 55*x + 366>,
               <103, {* -16, 0, 4, 12 *}, x^4 - 10*x^3 - 25*x^2 + 75*x + 32> *];
for e in expected do
  ps := [p : p in PrimesUpTo(e[1], F : coprime_to := N) | Norm(p) eq e[1]];
  assert #ps eq 3;
  for p in ps do
    assert {* Integers()! HeckeEigenvalue(f, p) : f in rational *} eq e[2];
    assert MinimalPolynomial(HeckeEigenvalue(quartic, p)) eq e[3];
  end for;
end for;
