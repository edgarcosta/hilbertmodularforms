procedure test_hecke_rejected_cached_splitting()
    SetSeed(5);
    R<x> := PolynomialRing(Rationals());
    F<w> := NumberField(x^3 - x^2 - 6*x + 7);
    qs := PrimesUpTo(47, F);
    N := qs[1];
    P := qs[6];
    O := MaximalOrder(QuaternionAlgebra(N, InfinitePlaces(F)));
    ZB := ZBasis(O);
    c := [2, -2, 1, 0, -1, 2, 1, -2, 2, -2, -2, 1];
    a := &+[c[i]*ZB[i] : i in [1..#ZB]];
    OL := LeftOrder(rideal<O | a^3>);

    // The cached precision-2 splitting fails validation modulo P.
    // The default maximal order O gives characteristic polynomial x.
    // pMatrixRing returns the splitting cached on OL whatever Precision is asked for, so this one reaches HeckeOperator.
    _, _ := pMatrixRing(OL, P : Precision := 2);
    S := NewSubspace(HilbertCuspForms(F, N) : QuaternionOrder := OL);
    T := HeckeOperator(S, P);
    error if R!CharacteristicPolynomial(T) ne x,
        "Expected Hecke characteristic polynomial x after rejecting the cached splitting.";
end procedure;

test_hecke_rejected_cached_splitting();
