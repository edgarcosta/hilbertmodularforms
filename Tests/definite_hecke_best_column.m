// HeckeEigenvalue in the definite method reads one column of the Hecke
// matrix, chosen by best_column. A column cached for several newforms at
// once could be zero for one of them, giving "Division by zero".
// With Magma 2.30-1 this happened for seeds 5 and 7 below (and 30 of
// seeds 1 to 120) at the first 6 primes. Whether a seed reaches the
// failing case may vary between Magma versions.
// Field 3.3.361.1, level (5) of norm 125, cuspidal new dimension 32.
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^3 - x^2 - 6*x + 7);
ZF := Integers(F);
N := 5*ZF;

expected := [* <7, {* x + 4, x + 4, x + 2, x - 2, x^3 - 3*x^2 - 16*x + 37,
                      x^3 - 2*x^2 - 5*x - 1, x^3 - x^2 - 16*x + 29,
                      x^3 - x^2 - 4*x - 1, x^4 + 4*x^3 - x^2 - 15*x - 8 *}>,
               <11, {* x + 1, x + 1, x - 3, x - 3, x^3 - 4*x^2 - x + 11,
                       x^3 + 5*x^2 + 2*x - 1, x^3 + 4*x^2 - 4*x - 8,
                       x^3 + 4*x^2 - 25*x - 53,
                       x^4 + 2*x^3 - 25*x^2 - 19*x + 3 *}> *];

for seed in [5, 7] do
  SetSeed(seed);
  M := HilbertCuspForms(F, N);
  dec := NewformDecomposition(NewSubspace(M));
  assert [Dimension(D) : D in dec] eq [1, 1, 1, 1, 3, 3, 3, 3, 4, 12];
  // Every newform at every prime, in this order, as in the failing runs
  for p in PrimesUpTo(3000, F : coprime_to := N)[1..6] do
    eigs := [* HeckeEigenvalue(Eigenform(D), p) : D in dec *];
    mps := {* MinimalPolynomial(eigs[i]) : i in [1..#dec] | Dimension(dec[i]) le 4 *};
    for e in expected do
      if Norm(p) eq e[1] then
        assert mps eq e[2];
      end if;
    end for;
  end for;
end for;
