// When an ideal class representative is not coprime to the level, HeckeMatrix2
// builds new representatives from those of record 1. It reset ridsnew inside
// the loop over the classes, so only the last class was replaced and the
// others kept representatives in the support. The indefinite method then
// failed: the operator at infinity with "This is a serious error; please
// report" (before #647, "Variable 'lambda' has not been initialized"), and
// T_p for p dividing the norm of a representative with "Variable 'p_reps' has
// not been initialized".
//
// Over the cubic field of discriminant 1957 (class number 2, narrow class
// number 4), at the prime of norm 5, the dimension and T_p at the prime of
// norm 2 must match Magma's own HilbertCuspForms.
//
// The seed is fixed because, for about 1 seed in 16, the operator at infinity
// computed here is not an involution and basis_of_plus_subspace fails; that is
// a separate problem.

SetSeed(1);
R<x> := PolynomialRing(Rationals());
F := NumberField(x^3 - x^2 - 9*x + 10);
ZF := Integers(F);
N := [I : I in IdealsUpTo(5, ZF) | Norm(I) eq 5][1];
M := HilbertCuspForms(F, N, [2, 2, 2]);
assert not IsDefinite(M);
assert Dimension(M) eq 48;
P := [Q : Q in PrimesUpTo(2, F) | Norm(Q) eq 2][1];
expected := (x^2 - 3)^2 * (x^2 + 3)^2 * (x^3 - x^2 - 3*x + 1) * (x^3 + x^2 - 3*x - 1)
  * (x^6 + 7*x^4 + 11*x^2 + 1)
  * (x^7 - 3*x^6 - 8*x^5 + 25*x^4 + 17*x^3 - 52*x^2 - 15*x + 21)
  * (x^7 + 3*x^6 - 8*x^5 - 25*x^4 + 17*x^3 + 52*x^2 - 15*x - 21)
  * (x^14 + 25*x^12 + 248*x^10 + 1239*x^8 + 3255*x^6 + 4264*x^4 + 2409*x^2 + 441);
assert CharacteristicPolynomial(HeckeOperator(M, P)) eq expected;
