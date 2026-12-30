// Over the cubic field of discriminant 1957 at the prime of norm 5, two
// ideal classes can have equal left orders with different Fuchsian groups.
// HeckeMatrix1 then described the second with the first one's presentation,
// so the operator at infinity was not an involution, and
// basis_of_plus_subspace failed its assert.
//
// Which classes coincide depends on the random representatives: with Magma
// 2.30-1 the seeds below gave T^2 ne 1 before the fix.

R<x> := PolynomialRing(Rationals());
F := NumberField(x^3 - x^2 - 9*x + 10);
ZF := Integers(F);
N := [I : I in IdealsUpTo(5, ZF) | Norm(I) eq 5][1];
for seed in [23, 26] do
  SetSeed(seed);
  M := HilbertCuspForms(F, N, [2, 2, 2]);
  O := QuaternionOrder(M);
  chi := HeckeCharacterGroup(N, [1 .. 3]).0;
  T := HeckeMatrix2(FuchsianGroup(O), N, "Infinity", [2, 2, 2], chi);
  assert T^2 eq 1;
end for;
