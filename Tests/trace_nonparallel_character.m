// test-time: ~7s
// The trace formula in nonparallel weight with a character of order > 2,
// compared with the definite method. The trace lies in L = F(zeta_m); its value
// is read under the embedding that is the first real place on F and sends
// zeta_m to exp(2*pi*i/m). The definite traces must agree with these values
// under a single complex embedding of their field, for every operator.

R<x> := PolynomialRing(Rationals());
C := ComplexField(60);
// <d, norm of the level, order of chi, weight, dimension>
cases := [<13, 13, 3, [2, 4], 3>, <13, 13, 6, [3, 5], 10>, <2, 25, 4, [3, 5], 8>];
for c in cases do
  d, nN, ord, k, dim := Explode(c);
  F := NumberField(x^2 - d);
  ZF := Integers(F);
  v1 := RealPlaces(F)[1];
  G := GradedRingOfHMFs(F, 20);
  N := [I : I in IdealsUpTo(nN, F) | Norm(I) eq nN][1];
  H := HeckeCharacterGroup(N, [1, 2]);
  chi := [c : c in Elements(H) | Order(c) eq ord and IsCompatibleWeight(c, k)][1];
  M := HilbertCuspForms(F, N, chi, k);
  assert Dimension(M) eq dim;
  Mk := HMFSpace(G, N, k, chi);
  m := CyclotomicOrder(Parent(chi)`TargetRing);
  z := Exp(2*Pi(C)*C.1/m);
  iota := func<a | Parent(a) cmpeq F select C!Evaluate(a, v1)
                   else &+[C!Evaluate(c, v1) * z^(i-1) : i->c in Eltseq(a)]>;
  assert Abs(iota(Trace(Mk, 1*ZF)) - dim) lt 10^-30;
  J := {};
  first := true;
  for P in [P : P in PrimesUpTo(30, F) | IsCoprime(P, N)][1..3] cat [pa[1] : pa in Factorization(N)] do
    a := iota(Trace(Mk, P));
    b := Trace(HeckeOperator(M, P));
    js := {j : j in [1..Degree(Parent(b))] | Abs(C!Conjugate(b, j) - a) lt 10^-30};
    J := first select js else J meet js;
    first := false;
  end for;
  assert #J gt 0;
end for;
