// test-time: ~5s
// The trace formula in nonparallel weight, compared with the definite method.
// At the i-th real place the weight representation is det^(m_i) Sym^(k_i - 2),
// m_i = (Max(k) - k_i)/2, so the weight factor is prod_i v_i(n^(m_i) D_{k_i-1}(t, n)).
// It is not rational: Trace returns the element of F whose image under the first
// real place it is. The definite traces lie in a larger field; they are compared
// through the embedding of F into it that matches the first real place.

R<x> := PolynomialRing(Rationals());
// <d, norm of the level, norm of the conductor, weight, dimension>
cases := [<5, 11, 1, [2, 4], 1>, <5, 11, 1, [4, 2], 1>, <5, 5, 5, [3, 5], 1>, <10, 2, 1, [2, 4], 2>];
for c in cases do
  d, nN, nc, k, dim := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  v1 := RealPlaces(F)[1];
  G := GradedRingOfHMFs(F, 20);
  N := [I : I in IdealsUpTo(nN, F) | Norm(I) eq nN][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) le 2 and Norm(Conductor(c)) eq nc and IsCompatibleWeight(c, k)][1];
  M := HilbertCuspForms(F, N, chi, k);
  if NarrowClassNumber(F) gt 1 then
    M := HeckeCharacterSubspace(M, chi);
  end if;
  assert Dimension(M) eq dim;
  Mk := HMFSpace(G, N, k, chi);
  assert F!Trace(Mk, 1*ZF) eq dim;
  Ps := [P : P in PrimesUpTo(30, F) | IsCoprime(P, N)][1..3] cat [pa[1] : pa in Factorization(N)];
  K := BaseRing(HeckeOperator(M, Ps[1]));
  e := [e : e in [hom<F -> K | r[1]> : r in Roots(DefiningPolynomial(F), K)]
          | Abs(Conjugate(e(F.1), 1) - Evaluate(F.1, v1)) lt 10^-10][1];
  for P in Ps do
    assert e(F!Trace(Mk, P)) eq K!Trace(HeckeOperator(M, P));
  end for;
end for;

// Over Q(sqrt 3) the totally positive unit 2 + sqrt 3 is not a square, so T(mm)
// depends on the choice of generator of mm: refused.
F := NumberField(x^2 - 3);
Mk := HMFSpace(GradedRingOfHMFs(F, 10), 11*Integers(F), [2, 4]);
refused := false;
try
  _ := Trace(Mk, 1*Integers(F));
catch err
  refused := true;
end try;
assert refused;
