directory_existed := DirectoryExists("Precomputations");
F := QuadraticField(5);
M := GradedRingOfHMFs(F, 5);
Mk := HMFSpace(M, [4, 4]);
basis := EisensteinBasis(Mk);
assert #basis gt 0;
assert DirectoryExists("Precomputations") eq directory_existed;

filename := "Precomputations/save_and_load_test";
SaveBasis(filename, basis);
loaded, saved_basis := LoadBasis(filename : Mk := Mk);
assert loaded and saved_basis eq basis;

saved_basis := LoadOrBuildAndSave(Mk, EisensteinBasis, "_on_demand_test");
assert saved_basis eq basis;
cached_basis := LoadOrBuildAndSave(Mk, OldCuspFormBasis, "_on_demand_test");
assert cached_basis eq basis;
