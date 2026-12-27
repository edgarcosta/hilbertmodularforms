// SaveHeckePrecomputation writes the right ideal classes of a definite
// quaternion order and the tps stored on them; LoadHeckePrecomputation
// installs them on the same order built again, so that Hecke operators are
// computed from the saved data. The loaded operators must be those of the
// computed ones up to one change of basis, including at primes not saved and
// for a level at the support of the classes, which uses converted classes.

function intertwined(A, B)
  n := Nrows(A[1]);
  V := KMatrixSpace(BaseRing(A[1]), n, n);
  ker := Kernel(Matrix([&cat[Eltseq(A[k]*b - b*B[k]) : k in [1..#A]] : b in Basis(V)]));
  return exists{t : t in [1..5] | Determinant(&+[Random([-3..3]) * V!Eltseq(v) : v in Basis(ker)]) ne 0};
end function;

R<x> := PolynomialRing(Rationals());
// the power basis of F is not an integral basis
F<w> := NumberField(x^2 - 40);   // Q(sqrt 10), with w = 2 sqrt 10
ZF := Integers(F);
QO := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
N := Factorization(13*ZF)[1][1];
Ps := [P : P in PrimesUpTo(60, F) | P + N eq 1*ZF];
M := HilbertCuspForms(F, N, [2, 2] : QuaternionOrder := QO);
_ := [HeckeOperator(M, P) : P in Ps[1..4]];
Q := QO`RightIdealClasses[1]`support[1];
MQ := HilbertCuspForms(F, Q, [2, 2] : QuaternionOrder := QO);
PQ := [P : P in Ps | P + Q eq 1*ZF][1..2];
_ := [HeckeOperator(MQ, P) : P in PQ];
assert #QO`RightIdealClasses eq 2 and assigned QO`RightIdealClasses[2]`rids1;

fn := Sprintf("/tmp/hmf_tps_test_%o.txt", Random(10^9));
SaveHeckePrecomputation(QO, fn);
QO2 := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
assert not IsIdentical(QO, QO2);
LoadHeckePrecomputation(QO2, fn);
System("rm -f " cat fn);
assert #QO2`RightIdealClasses eq 2;
// the loaded tps are the saved ones, in coordinates
t1 := QO`RightIdealClasses[1]`tps;
t2 := QO2`RightIdealClasses[1]`tps;
assert #Keys(t1) eq 4 and #Keys(t2) eq 4;
for P in Keys(t1) do
  assert Keys(t1[P]) eq Keys(t2[P]);
  for k in Keys(t1[P]) do
    assert [Eltseq(a) : a in t1[P][k]] eq [Eltseq(a) : a in t2[P][k]];
  end for;
end for;

M2 := HilbertCuspForms(F, N, [2, 2] : QuaternionOrder := QO2);
idx := [1..4] cat [6, 7];
assert intertwined([HeckeOperator(M, Ps[k]) : k in idx], [HeckeOperator(M2, Ps[k]) : k in idx]);
MQ2 := HilbertCuspForms(F, Q, [2, 2] : QuaternionOrder := QO2);
assert intertwined([HeckeOperator(MQ, P) : P in PQ], [HeckeOperator(MQ2, P) : P in PQ]);

// loading needs an order without right ideal classes
try
  LoadHeckePrecomputation(QO2, fn);
  ok := false;
catch e
  ok := true;
end try;
assert ok;
