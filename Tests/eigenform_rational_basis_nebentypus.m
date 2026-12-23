// test-time: ~1s
// Eigenform calls SetRationalBasis, which changes the basis of the space.
// hecke_algebra kept its cached algebra (and generator t) unless the Hecke
// matrix field changed. In parallel weight 2 with a nebentypus of order > 2
// the minimal field is the field the matrices already live over, Q(zeta_d),
// so Eigenform took an eigenvector of t in the old basis, and HeckeEigenvalue
// failed with "Form does not seem to be an eigenform!".
//
// Witness: Q(sqrt5), level (13) (norm 169), weight [2,2], chi of order 3
// (new space of dimension 3) and of order 6 (newforms of dimensions 1 and 2).
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-x-1);
ZF := Integers(F);
N := 13*ZF;
H := HeckeCharacterGroup(N, [1,2]);
Ps := [P[1] : P in Factorization(q*ZF), q in [2, 3, 5, 11]];

for tup in [<3, [3]>, <6, [1,2]>] do
  d, dims := Explode(tup);
  chi := [c : c in Elements(H) | Order(c) eq d][1];
  D := NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, chi, [2,2])));
  assert Sort([Dimension(S) : S in D]) eq dims;
  for S in D do
    TPs := [HeckeOperator(S, P) : P in Ps];
    f := Eigenform(S);
    for i -> P in Ps do
      // raises "Form does not seem to be an eigenform!" without the fix
      e := HeckeEigenvalue(f, P);
      E := Parent(e);
      chiP := CharacteristicPolynomial(TPs[i]);
      assert Evaluate(ChangeRing(chiP, E), e) eq 0;
    end for;
  end for;
end for;
