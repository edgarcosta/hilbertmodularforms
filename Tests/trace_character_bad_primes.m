// test-time: ~10s
// The trace formula for characters of conductor > 1 at T(mm) with mm not
// coprime to the level, compared with U(P) from the definite method. At a prime
// P dividing both, only the roots x of x^2 - t*x + n that are units at P count,
// each weighted by chi(x), as in Cohen's mu(t, f, n). Covers P dividing the
// conductor (Q(sqrt 13), level 13) and P dividing only the level (Q(sqrt 5),
// level 20, conductor 5).

SetSeed(1);
R<x> := PolynomialRing(Rationals());
KK := CyclotomicField(24);
eqK := func<a, b | KK!a eq KK!b>;
// <d, norm of the level, norm of the conductor, order of chi, weight, dimension>
cases := [<13, 13, 13, 3, 2, 1>, <5, 20, 5, 2, 3, 2>];
for c in cases do
  d, nN, nc, ord, k, dim := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  G := GradedRingOfHMFs(F, 20);
  N := [I : I in IdealsUpTo(nN, F) | Norm(I) eq nN][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chis := [c : c in Elements(H) | Order(c) eq ord and Norm(Conductor(c)) eq nc
                                  and IsGamma1EisensteinWeight(c, [k, k])];
  assert #chis gt 0;
  for chi in chis do
    Mk := HMFSpace(G, N, [k, k], chi);
    M := HilbertCuspForms(F, N, chi, [k, k]);
    assert Dimension(M) eq dim;
    Q := [P : P in PrimesUpTo(20, F) | IsCoprime(P, N)][1];
    TQ := HeckeOperator(M, Q);
    for pa in Factorization(N) do
      P := pa[1];
      U := HeckeOperator(M, P);
      assert eqK(Trace(Mk, P), Trace(U));
      assert eqK(Trace(Mk, P^2), Trace(U^2));
      assert eqK(Trace(Mk, P*Q), Trace(U*TQ));
    end for;
  end for;
end for;
