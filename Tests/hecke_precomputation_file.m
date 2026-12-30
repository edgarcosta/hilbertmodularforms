// SaveHeckePrecomputation writes the right ideal classes of a definite
// quaternion order and the tps stored on them; LoadHeckePrecomputation
// installs them on the same order built again, so that Hecke operators are
// computed from the saved data. The loaded operators must be those of the
// computed ones up to one change of basis, including at primes not saved and
// for a level at the support of the classes, which uses converted classes.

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

fn, fh := TemporaryFile();
delete fh;
SaveHeckePrecomputation(QO, fn);
QO2 := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
assert not IsIdentical(QO, QO2);
LoadHeckePrecomputation(QO2, fn);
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
A := [HeckeOperator(M, Ps[k]) : k in idx];
B := [HeckeOperator(M2, Ps[k]) : k in idx];
assert IsIsomorphic(RModule(A), RModule(B));
MQ2 := HilbertCuspForms(F, Q, [2, 2] : QuaternionOrder := QO2);
AQ := [HeckeOperator(MQ, P) : P in PQ];
BQ := [HeckeOperator(MQ2, P) : P in PQ];
assert IsIsomorphic(RModule(AQ), RModule(BQ));

// loading needs an order without right ideal classes
try
  LoadHeckePrecomputation(QO2, fn);
  ok := false;
catch e
  ok := "already has right ideal classes" in Sprint(e);
end try;
assert ok;

// Change only the count in a list of four row indices.
lines := Split(Read(fn), "\n");
i := Index(lines, "4 1 2 3 4");
assert i ne 0;
lines[i] := "5 1 2 3 4";
fh := Open(fn, "w");
Puts(fh, Join(lines, "\n"));
delete fh;
QO3 := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
try
  LoadHeckePrecomputation(QO3, fn);
  ok := false;
catch e
  ok := "row count" in Sprint(e);
end try;
assert ok;

F := QuadraticField(10);
ZF := Integers(F);
QO := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
N := Factorization(13*ZF)[1][1];
P := Factorization(3*ZF)[1][1];
M := HilbertCuspForms(F, N, [2, 2] : QuaternionOrder := QO);
T := HeckeOperator(M, P);
SaveHeckePrecomputation(QO, fn);
QO2 := MaximalOrder(QuaternionAlgebra(1*ZF, InfinitePlaces(F)));
LoadHeckePrecomputation(QO2, fn);
Remove(fn);
M2 := HilbertCuspForms(F, N, [2, 2] : QuaternionOrder := QO2);
assert IsIsomorphic(RModule([T]), RModule([HeckeOperator(M2, P)]));
