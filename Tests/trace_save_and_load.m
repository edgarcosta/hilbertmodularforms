directory_existed := DirectoryExists("Precomputations");
F := QuadraticField(5);
ZF := Integers(F);
M := GradedRingOfHMFs(F, 1);
HMFTracePrecomputation(M, [1*ZF] : SaveAndLoad := false);
assert DirectoryExists("Precomputations") eq directory_existed;
uncached_count := #Keys(ClassNumbersPrecomputation(M));
HMFTracePrecomputation(M, [1*ZF, 2*ZF]);
triples := ClassNumbersPrecomputation(M);
assert #Keys(triples) gt uncached_count;

M2 := GradedRingOfHMFs(F, 1);
HMFTracePrecomputation(M2, [1*ZF]);
assert ClassNumbersPrecomputation(M2) eq triples;
