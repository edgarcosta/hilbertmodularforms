// test-time: ~2s
// The definite method with a nebentypus of order > 2 in weight above 2: the
// weight matrices are defined over the weight base field L, and the Hecke
// matrices over the compositum of L with Q(zeta_d). Implicit coercion and
// StrongCoerce embed L into that compositum differently, so the invariant
// subspaces were computed with one embedding and the Hecke matrices with the
// other. The Hecke polynomials then had coefficients of degree 8 over Q.
//
// Witness: F = Q(sqrt5), level (7), chi of order 3 in weights [4,4] and [2,4],
// and of order 6 in weight [3,3]. The coefficients of the characteristic
// polynomial of T_2 must lie in Q(zeta_3), or F(zeta_3) in nonparallel weight.
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-x-1);
ZF := Integers(F);
N := 7*ZF;
H := HeckeCharacterGroup(N, [1,2]);
Q3 := CyclotomicField(3);
F3 := Compositum(F, Q3);

for tup in [<3, [4,4], 8, Q3>, <3, [2,4], 2, F3>, <6, [3,3], 3, Q3>] do
  d, k, dim, K := Explode(tup);
  chis := [c : c in Elements(H) | Order(c) eq d and IsCompatibleWeight(c, k)];
  assert #chis gt 0;
  M := HilbertCuspForms(F, N, chis[1], k);
  assert Dimension(M) eq dim;
  T := HeckeOperator(M, 2*ZF);
  C := BaseRing(T);
  assert &and[IsSubfield(sub<C | a>, K) : a in Coefficients(CharacteristicPolynomial(T))];
  // NewformDecomposition used to fail, since hecke_matrix_field built a new
  // compositum, a different field object from the Hecke matrices' base ring
  assert &+[Dimension(S) : S in NewformDecomposition(NewSubspace(M))] eq dim;
end for;

// The newforms with cubic chi in weight [4,4] have character chi: for p prime
// to the level, a_p = chi(p) * conj(a_p), where zeta_3 is the one in the
// coefficient field (relative over Q(zeta_3), or Q(zeta_3) itself).
for chi in [c : c in Elements(H) | Order(c) eq 3] do
  D := NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, chi, [4,4])));
  assert [Dimension(S) : S in D] eq [1, 2, 5];
  for S in D do
    f := Eigenform(S);
    K0 := Parent(HeckeEigenvalue(f, 2*ZF));
    K := AbsoluteField(K0);
    z := IsAbsoluteField(K0) select K!K0.1 else K!K0!BaseField(K0).1;
    assert MinimalPolynomial(z) eq CyclotomicPolynomial(3);
    for p in [P[1] : P in Factorization(q*ZF), q in [2, 3, 5, 11]] do
      a := K!HeckeEigenvalue(f, p);
      c := Eltseq(Q3!chi(p));
      v := c[1] + c[2]*z;
      ca := Conjugates(a);
      cv := Conjugates(v);
      assert Max([Abs(ca[i] - cv[i]*ComplexConjugate(ca[i])) : i in [1..Degree(K)]]) lt 10^-20;
    end for;
  end for;
end for;
