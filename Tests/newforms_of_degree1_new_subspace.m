// NewformDecomposition with Dimensions := [1] goes through NewformsOfDegree1,
// which counts the oldforms of degree 1 from the lower levels on the raw
// space of each one. RawSpace copied M`rids but not M`support, so get_rids
// failed with "Attribute 'support' ... not assigned". With that fixed, the
// search on the new subspace still ran forever: it expected oldforms from
// every proper divisor of the level, which a new subspace does not contain.
// Over Q(sqrt5) at level 31, the product of the two primes of norm 31.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - 5);
ZF := Integers(F);
N := 31*ZF;
Ps := PrimesUpTo(50, F);

NF1 := NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, [2, 2])) : Dimensions := [1]);
assert [Dimension(X) : X in NF1] eq [1, 1, 1, 1];
ev1 := {[HeckeEigenvalue(Eigenform(X), P) : P in Ps] : X in NF1};

NF := NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, [2, 2])));
assert Sort([Dimension(X) : X in NF]) eq [1, 1, 1, 1, 2, 2, 2, 5];
ev := {[HeckeEigenvalue(Eigenform(X), P) : P in Ps] : X in NF | Dimension(X) eq 1};
assert ev1 eq ev;
