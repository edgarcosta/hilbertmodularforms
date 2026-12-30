// test-time: ~5s
// NewformDecomposition in nonparallel weight over Q(sqrt5). The Hecke matrices
// live over a quartic weight base field K, which contains F through two
// embeddings. The characteristic polynomial of the Hecke algebra generator is
// factored over F; each factor must be lifted back to K by the same embedding
// that descended it, otherwise the "component" is not Hecke-stable. Such a
// component made HeckeEigenvalue fail with "The hecke_matrix_field seems to be
// wrong!" at level 71.1 (and other levels of norm 71 to 149).
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-x-1);
ZF := Integers(F);
sigma := hom<F -> F | 1 - w>;

N := ideal<ZF | 71, w + 8>;           // LMFDB label 71.1
P4 := 2*ZF;
P5 := ideal<ZF | 5, w + 2>;
P9 := 3*ZF;
P11 := ideal<ZF | 11, w + 3>;
primes := [P4, P5, P9, P11];
galois_stable := [P4, P5, P9];

// The package gives both values after the fix, with independent checks of commutation, integrality, and Galois conjugacy.
// eigenvalues of the rational newform in weight [2,4] at P4, P5, P9, P11
a24 := [2*w - 12, -3*w - 16, -15*w + 18, 33*w - 44];
// characteristic polynomial of T_P4 on the cubic newform space in weight [2,4]
S<y> := PolynomialRing(F);
charpoly_T4_cubic := y^3 + (-2*w - 4)*y^2 + (16*w - 128)*y + 480;

eigenvalues := AssociativeArray();
for k in [[2,4], [4,2]] do
  Snew := NewSubspace(HilbertCuspForms(F, N, k));
  ND := NewformDecomposition(Snew);
  assert Sort([Dimension(D) : D in ND]) eq [1, 3];
  for D in ND do
    // each component must be Hecke-stable: operators commute, and their
    // characteristic polynomials are integral over F
    Ts := [HeckeOperator(D, P) : P in primes];
    assert forall{i : i, j in [1..#Ts] | Ts[i]*Ts[j] eq Ts[j]*Ts[i]};
    f := Eigenform(D);
    for P in primes do
      a := HeckeEigenvalue(f, P);
      mp := MinimalPolynomial(a, F);
      assert Degree(mp) eq Dimension(D);
      assert forall{c : c in Eltseq(mp) | IsIntegral(c)};
    end for;
    if Dimension(D) eq 1 then
      eigenvalues[k] := [F!HeckeEigenvalue(f, P) : P in primes];
    elif k eq [2,4] then
      assert MinimalPolynomial(HeckeEigenvalue(f, P4), F) eq charpoly_T4_cubic;
    end if;
  end for;
end for;

assert eigenvalues[[2,4]] eq a24;
// weight [4,2] is the Galois conjugate of weight [2,4] at Galois-stable primes
for i -> P in primes do
  if P in galois_stable then
    assert eigenvalues[[4,2]][i] eq sigma(eigenvalues[[2,4]][i]);
  end if;
end for;
