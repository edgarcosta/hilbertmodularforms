// When an ideal class representative is not coprime to the level,
// HeckeMatrix2 conjugates the fundamental domain by some delta onto a disc
// centered at z0 = delta*Center(Dold).  A large delta puts z0 near the real
// line, and computing z0 at the precision of Dold then lost enough digits
// that FundamentalDomain failed, either at the side-pairing assertion in
// GrpPSL2Shim/mingens.m or with "Domain asserted, but not a fundamental
// domain".  The representatives are random, and the failing case also
// depends on the earlier levels, so we run 21.1, 21.2 and 21.3 with one seed.
// With Magma 2.30-1 this failed at 21.3.  Whether a seed reaches the failing
// case may vary between Magma versions.
// Field 3.3.1929.1, weight [2,2,2], indefinite method.
R<x> := PolynomialRing(Rationals());
F := NumberField(x^3 - x^2 - 10*x + 13);
// The ideals as LMFDBIdeal gives them: other generators take another path
levels := [LMFDBIdeal(F, lb) : lb in ["21.1", "21.2", "21.3"]];
for N in levels do
  SetSeed(81);
  M := HilbertCuspForms(HMFSpace(GradedRingOfHMFs(F, 10), N, [2,2,2]));
  assert not IsDefinite(M);
  assert Dimension(M) eq 118;
end for;
