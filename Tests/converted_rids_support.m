// When a level reuses the right ideal classes of an earlier level of the
// same quaternion order, it converts them, and get_tps_for_rids computed the
// tps on the original classes without passing their support. precompute_tps
// then treated every prime as outside the support and called ElementsOfNorm
// (Magma's Neighbors) at primes in it, which failed "assert min_val eq 0"
// in package/Algebra/AlgAss/ideals.m.
//
// Over Q(sqrt 397), computing level 1 and then a level of norm 3 with the
// same order failed this way in the degeneracy maps of NewSubspace. The new
// space at the second level must decompose as it does when computed first.

R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2 - x - 99);
ZF := Integers(F);
QO := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
NF1 := NewformDecomposition(NewSubspace(HilbertCuspForms(F, 1*ZF, [2, 2] : QuaternionOrder := QO)));
assert Sort([Dimension(X) : X in NF1]) eq [1, 2, 15];
N := ideal<ZF | 2*w + 19>;
assert Norm(N) eq 3;
NF := NewformDecomposition(NewSubspace(HilbertCuspForms(F, N, [2, 2] : QuaternionOrder := QO)));
assert Sort([Dimension(X) : X in NF]) eq [1, 10, 13];
