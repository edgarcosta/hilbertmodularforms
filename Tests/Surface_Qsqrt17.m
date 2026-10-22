// test-time: ~51s
// HilbertModularVariety end-to-end test: Q(sqrt(17)), level 1
// Known: generators in weights [2,4,4,6,6,6,8], 9 relations
// Expected: 1 component (h+ = 1), certified, dimension 2
// Resources: ~54s CPU, ~188 MB RAM
printf "HilbertModularVariety on Q(sqrt(17)), level 1...";
t0 := Cputime(); walltime := Time();
F := QuadraticField(17);
ZF := Integers(F);
NN := 1*ZF;
comp_data, schemes, certified, proofs := HilbertModularVariety(F, NN : MaxB := 20);
assert certified;
assert #proofs eq 1 and proofs[1]`Status eq "domain proved";
assert proofs[1]`Ideal eq Ideal(schemes[1]);
assert #Keys(comp_data) eq 1;
assert #schemes eq 1;
assert Dimension(schemes[1]) eq 2;
M := GradedRingOfHMFs(F, 1);
assert HilbertSeriesSanityCheck(M, NN, schemes);
// Check generator weights against Mayer 2007 (thesis, RWTH Aachen), Thm 6.5.1 p.134,
// a ring with multipliers in half-integral weights; compare its even trivial-multiplier
// part. Hermann 1981 (Math. Ann. 256, 191-197), Satz 5, has only the symmetric even
// subring [2,4,4,6,6].
bb := NarrowClassGroupReps(M)[1];
weights := Sort(&cat[[Weight(f)[1] : f in comp_data[bb][1][k]] : k in Keys(comp_data[bb][1])]);
assert weights eq [2,4,4,6,6,6,8];
printf "PASSED (CPU: %os, Wall: %os, Mem: %oMB)\n", Cputime(t0), Time(walltime), GetMemoryUsage() div (1024^2);
