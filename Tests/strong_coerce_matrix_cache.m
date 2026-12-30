// StrongCoerceMatrix caches its matrix ring maps by the defining polynomial
// of the target field. A field built again from the same polynomial is not
// equal to the first, and the cached map returned a matrix over the old
// field: assigning it into a sequence over the new one then failed with
// "Sequence mutation failed" (the indefinite method with a character of
// order > 2 builds such a field per generator).

R<x> := PolynomialRing(Rationals());
K := NumberField(x^2 - 5);
f := DefiningPolynomial(Compositum(K, CyclotomicField(5)));
L1 := NumberField(f);
L2 := NumberField(f);
assert L1 ne L2;
A := Matrix(K, 2, 2, [K.1, 1, 0, 2*K.1]);
B1 := StrongCoerceMatrix(L1, A);
B2 := StrongCoerceMatrix(L2, A);
assert BaseRing(B1) cmpeq L1;
assert BaseRing(B2) cmpeq L2;
// both images are the same matrix, coordinate by coordinate
assert Eltseq(B1) eq [L1!Eltseq(b) : b in Eltseq(B2)];
seq := [ZeroMatrix(L2, 2, 2)];
seq[1] := B2;
