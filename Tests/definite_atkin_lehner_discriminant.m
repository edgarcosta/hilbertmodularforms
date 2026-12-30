// AtkinLehnerOperator failed "assert e gt 0" at a prime dividing the
// discriminant of the definite quaternion order. Over the cubic field of
// discriminant 81, the level 361.5 is the product of two primes of norm 19
// and the order is ramified at one of them, P. The space is new at P, and in
// parallel weight 2 with trivial character W_P = -T_P there, as W_Q = -T_Q
// at the other prime Q (computed as before).

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^3 - 3*x - 1);
ZF := Integers(F);
N := ideal<ZF | 7 + 6*w - 2*w^2>;
S := NewSubspace(HilbertCuspForms(F, N, [2, 2, 2]));
D := Discriminant(QuaternionOrder(S));
P := [t[1] : t in Factorization(N) | t[1] eq D][1];
Q := [t[1] : t in Factorization(N) | t[1] ne D][1];
NF := NewformDecomposition(S);
assert Sort([Dimension(X) : X in NF]) eq [1, 1, 1, 1, 2, 3];

// Ramifying at Q puts P in the Eichler level, so we can check the sign
// independently on the same newspace. The trace must be nonzero to detect it.
O := MaximalOrder(QuaternionAlgebra(Q, RealPlaces(F)));
S2 := NewSubspace(HilbertCuspForms(F, N, [2, 2, 2]) : QuaternionOrder := O);
t := Trace(AtkinLehnerOperator(S2, P));
assert t ne 0;
assert Trace(AtkinLehnerOperator(S, P)) eq t;

for X in NF do
  for p in [P, Q] do
    W := AtkinLehnerOperator(X, p);
    assert W eq -HeckeOperator(X, p);
    assert W^2 eq W^0;
  end for;
end for;
