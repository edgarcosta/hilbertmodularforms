// test-time: ~4s
// CuspDimension uses the trace formula for every character of conductor 1 in
// parallel weight, not only the trivial one. Before, it built the space with
// the definite method for any nontrivial character, which over Q(sqrt 34) was
// about 20 times slower. The values must agree with that space.
//
// Q(sqrt 34) has h = 2 and h+ = 4, with characters of order 4; weight 3 checks
// odd weight.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 34);
ZF := Integers(F);
G := GradedRingOfHMFs(F, 20);
P3 := Factorization(3*ZF)[1][1];
checked := 0;
for N in [1*ZF, P3] do
  H := HeckeCharacterGroup(N, [1, 2]);
  for k in [[2, 2], [3, 3]] do
    for chi in [c : c in Elements(H) | Conductor(c) eq 1*ZF and not IsTrivial(c)
                                       and IsGamma1EisensteinWeight(c, k)] do
      Mk := HMFSpace(G, N, k, chi);
      d := CuspDimension(Mk);
      assert not assigned Mk`MagmaSpace;  // computed by the trace formula
      assert d eq Dimension(HilbertCuspForms(Mk));
      checked +:= 1;
    end for;
  end for;
end for;
assert checked ge 4;
