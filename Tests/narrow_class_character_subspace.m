// test-time: ~2s
// HilbertCuspForms(F, N, chi, k) only uses the restriction of chi to
// (Z_F/N)^*, so over a field of narrow class number > 1 it contains the forms
// of every character with that restriction. HeckeCharacterSubspace cuts out
// those of chi with diamond operators. It used generators of the wide class
// group, which misses the narrow part: over Q(sqrt3) (class number 1, narrow
// class number 2) it returned the whole space for chi and for chi * sign.
//
// A form of weight k has chi_v(-1) = (-1)^k_v at each real place v, so the
// space for a character of the wrong signature is 0.
R<x> := PolynomialRing(Rationals());

// returns the trivial character and the narrow class group character eta,
// as elements of the character group modulo N and both real places
function trivial_and_eta(F, N)
  H := HeckeCharacterGroup(N, [1,2]);
  etas := [c : c in Elements(H) | Order(c) eq 2 and Conductor(c) eq 1*Integers(F)];
  assert #etas eq 1;
  return H!1, etas[1];
end function;

// Q(sqrt10): class number = narrow class number = 2, eta of signature (+,+)
F<w> := NumberField(x^2-10);
ZF := Integers(F);
N := 1*ZF;
one, eta := trivial_and_eta(F, N);
P := Factorization(2*ZF)[1][1];
assert not IsPrincipal(P) and eta(P) eq -1;
for tup in [<[2,2], 2, 0>, <[4,4], 8, 4>] do
  k, d1, deta := Explode(tup);
  S1 := HeckeCharacterSubspace(HilbertCuspForms(F, N, one, k), one);
  Seta := HeckeCharacterSubspace(HilbertCuspForms(F, N, eta, k), eta);
  assert Dimension(S1) eq d1;
  assert Dimension(Seta) eq deta;
  // a_P = eta(P) * conj(a_P) = -conj(a_P) on the eta part: the eigenvalues
  // of T_P are purely imaginary (or 0), so those of T_P^2 are at most 0
  if deta gt 0 then
    T := HeckeOperator(Seta, P);
    rts := Roots(CharacteristicPolynomial(T^2), RealField(30));
    assert &+[r[2] : r in rts] eq deta and &and[r[1] le 0 : r in rts];
  end if;
end for;

// Q(sqrt3): class number 1, narrow class number 2, eta of signature (-,-).
// The trivial character and eta have the same restriction to (Z_F/N)^*, so
// IsCompatibleWeight, which only checks units, accepts both; only the one
// whose signature is sign^k has forms, and HilbertCuspForms returns the zero
// space for the other.
// The space for the compatible one still contains the forms of both, and
// projecting it onto the incompatible one must give 0. The generator (w) of
// the nontrivial narrow class is coprime to the prime of norm 11 but not to
// the levels (w) and (w+3), where it has to be replaced by a prime ideal
// coprime to the level in the same narrow class.
F<w> := NumberField(x^2-3);
ZF := Integers(F);
for tup in [<Factorization(11*ZF)[1][1], [3,3], 4>,
            <Factorization(11*ZF)[1][1], [4,4], 10>,
            <ideal<ZF | w>, [3,3], 2>,
            <ideal<ZF | w+3>, [4,4], 10>] do
  N, k, d := Explode(tup);
  one, eta := trivial_and_eta(F, N);
  good, bad := Explode(IsEven(k[1]) select [one, eta] else [eta, one]);
  assert IsCompatibleWeight(bad, k) and IsCompatibleWeight(good, k);
  assert Dimension(HilbertCuspForms(F, N, bad, k)) eq 0;
  M := HilbertCuspForms(F, N, good, k);
  assert Dimension(HeckeCharacterSubspace(M, good)) eq d;
  assert Dimension(HeckeCharacterSubspace(M, bad)) eq 0;
end for;

// The zero space returned for a character of the wrong signature behaves like
// any other space: it is its own new subspace and its own projection, with no
// newforms and 0 x 0 operators.
one := HeckeCharacterGroup(1*ZF, [1,2])!1;
M := HilbertCuspForms(F, 1*ZF, one, [3,3]);
P := Factorization(2*ZF)[1][1];
for S in [M, NewSubspace(M), HeckeCharacterSubspace(NewSubspace(M), one)] do
  assert Dimension(S) eq 0;
  assert #NewformDecomposition(S) eq 0;
  assert NumberOfRows(HeckeOperator(S, P)) eq 0;
  assert NumberOfRows(DiamondOperator(S, P)) eq 0;
end for;
