// test-time: ~4.5m
// The Jacobian option preserves the certified level-one presentation.
// Gundlach 1963 (Math. Ann. 152, 226-256), Satz 8-10 pp.247-248, gives all
// weights [2,5,6,15]; Hirzebruch 1976 (Russian Math. Surveys 31:5, 96-110),
// Cor. 1 pp.108-109, states the even ring [2,6,10,20].
procedure test_surface_qsqrt5_jacobian()
  F := QuadraticField(5);
  N := 1*Integers(F);
  data, schemes, certified := HilbertModularVariety(F, N
      : MaxB := 30, JacobianGenerator := true);
  assert certified;
  assert #Keys(data) eq 1 and #schemes eq 1;
  assert Dimension(schemes[1]) eq 2;
  M := GradedRingOfHMFs(F, 1);
  assert HilbertSeriesSanityCheck(M, N, schemes);
  gens := data[NarrowClassGroupReps(M)[1]][1];
  R := ConstructWeightedPolynomialRing(gens);
  assert [WeightedDegree(R.i) : i in [1..Rank(R)]] eq [2, 6, 10, 20];
end procedure;

test_surface_qsqrt5_jacobian();
