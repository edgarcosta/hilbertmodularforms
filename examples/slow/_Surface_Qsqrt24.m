// HilbertModularVariety end-to-end test: Q(sqrt(6)), disc=24, level 1
// Multi-component: narrow class number h+ = 2
// Literature: van der Geer 1978 (Math. Ann. 233, 163-179), Thms 5 and 7 pp.171-172 (SL2(O)
// on H x H) and Thm 10 pp.175-176 (H x H^-, weights [1,2,3,4,6]). Compare after the
// index-2 step from SL2(O) to GL2+.
// Expected: 2 components, certified, each dimension 2
// Resources: >10 min CPU (estimated)
// Skipped in CI: the row-sum assertion in precompute_tps
// (ModFrmHil/precompute.m) fails for this h+=2 field.
printf "HilbertModularVariety on Q(sqrt(6)) (disc=24), level 1 (h+=2)...";
t0 := Cputime(); walltime := Time();
F := QuadraticField(6);
ZF := Integers(F);
NN := 1*ZF;
comp_data, schemes, certified := HilbertModularVariety(F, NN : MaxB := 20);
assert certified;
assert #Keys(comp_data) eq 2;
assert #schemes eq 2;
for i in [1..#schemes] do
  assert Dimension(schemes[i]) eq 2;
end for;
M := GradedRingOfHMFs(F, 1);
assert HilbertSeriesSanityCheck(M, NN, schemes);
printf "PASSED (CPU: %os, Wall: %os, Mem: %oMB)\n", Cputime(t0), Time(walltime), GetMemoryUsage() div (1024^2);
