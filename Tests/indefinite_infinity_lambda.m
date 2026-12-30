// HeckeMatrix1 computes the operator at infinity (which the indefinite
// method uses for the dimension) the hard way when the element of negative
// norm is not coprime to the ideal classes, and that branch did not return
// lambda; HeckeMatrix2 then failed with "Variable 'lambda' has not been
// initialized".
//
// Over the cubic field of discriminant 1257, 2 is inert and the narrow
// class number is 2. The full space of level 2 uses the indefinite method
// and the level 1 space is 0, so the full space equals its new subspace,
// which the definite method computes: the dimensions and the Hecke
// polynomials of the two methods must agree.

R<x> := PolynomialRing(Rationals());
F := NumberField(x^3 - x^2 - 8*x + 9);
ZF := Integers(F);
N := 2*ZF;
M := HilbertCuspForms(F, N, [2, 2, 2]);
Mn := NewSubspace(M);
assert not IsDefinite(M) and IsDefinite(Mn);
assert Dimension(HilbertCuspForms(F, 1*ZF, [2, 2, 2])) eq 0;
assert Dimension(M) eq 18;
assert Dimension(Mn) eq 18;
p := Factorization(3*ZF)[1][1];
assert CharacteristicPolynomial(HeckeOperator(M, p)) eq
       CharacteristicPolynomial(HeckeOperator(Mn, p));
