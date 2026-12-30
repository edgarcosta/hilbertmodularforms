// test-time: ~8s
// The trace formula for characters of conductor > 1 and order > 2. Each optimal
// embedding is weighted by chi at the image of x, not by its conjugate, and the
// constant term of T(P^2) has <P> acting by chi(P): weighting by the conjugate
// gives wrong traces of T(P). Compared with the definite method, which needs the
// convention fix of #609 for these characters; in weight 2 the definite
// diamond operator, which needs #614, confirms that <P> acts by chi(P).

SetSeed(1);
R<x> := PolynomialRing(Rationals());
KK := CyclotomicField(24);
eqK := func<a, b | KK!a eq KK!b>;
// <d, norm of the level, order of chi, weight, dimension>
cases := [<13, 13, 3, 2, 1>, <13, 13, 6, 3, 4>, <17, 17, 4, 2, 4>];
for c in cases do
  d, nN, ord, k, dim := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  G := GradedRingOfHMFs(F, 20);
  N := [I : I in IdealsUpTo(nN, F) | Norm(I) eq nN][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  for chi in [c : c in Elements(H) | Order(c) eq ord and Conductor(c) eq N
                                     and IsGamma1EisensteinWeight(c, [k, k])] do
    Mk := HMFSpace(G, N, [k, k], chi);
    M := HilbertCuspForms(F, N, chi, [k, k]);
    assert Dimension(M) eq dim;
    assert Rationals()!Trace(Mk, 1*ZF) eq dim;
    for P in [P : P in PrimesUpTo(20, F) | IsCoprime(P, N)][1..2] do
      T := HeckeOperator(M, P);
      assert eqK(Trace(Mk, P), Trace(T));
      // <P> acts by chi(P) (narrow class number 1); the definite diamond
      // operator agrees in weight 2, where it is checked as well
      if k eq 2 then
        assert eqK(Trace(DiamondOperator(M, P)), dim * KK!chi(P));
      end if;
      assert eqK(Trace(Mk, P^2), KK!Trace(T^2) - Norm(P)^(k-1) * dim * KK!chi(P));
    end for;
  end for;
end for;
