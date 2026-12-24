// test-time: ~8s
// The trace formula for characters of conductor > 1 over a field of narrow class
// number > 1: Q(sqrt 10), whose class group has order 2. Trace sums over the
// class representatives aa, taken coprime to the level, and in the term for aa
// the embeddings count only conductors dividing ff * aa^-1. Without that
// restriction the dimension below came out 28 and the traces were wrong.
// The values were checked against the chi-part of the definite space.

R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 10);
ZF := Integers(F);
assert ClassNumber(F) eq 2;
G := GradedRingOfHMFs(F, 20);
N := [I : I in IdealsUpTo(37, F) | Norm(I) eq 37][1];
H := HeckeCharacterGroup(N, [1, 2]);
chis := [c : c in Elements(H) | Order(c) eq 3 and Conductor(c) eq N
                                and IsGamma1EisensteinWeight(c, [2, 2])];
assert #chis eq 2;

KK := CyclotomicField(12);
w := KK.1^2; // a primitive 6th root of unity
// sum of Tr T(P) over the narrowly principal primes P of norm 31, resp. 41
expected := {<40*w - 20, 6*w>, <20 - 40*w, 6 - 6*w>}; // one pair per chi
got := {};
for chi in chis do
  Mk := HMFSpace(G, N, [2, 2], chi);
  assert Rationals()!Trace(Mk, 1*ZF) eq 26;
  sums := [];
  for q in [31, 41] do
    Ps := [P : P in PrimesUpTo(q, F) | Norm(P) eq q and IsNarrowlyPrincipal(P)];
    assert #Ps eq 2;
    Append(~sums, &+[KK!Trace(Mk, P) : P in Ps]);
  end for;
  Include(~got, <sums[1], sums[2]>);
end for;
assert got eq expected;
