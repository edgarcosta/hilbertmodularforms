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
// At a prime of norm 11, only one of 1 and eta has the signature of k.
F<w> := NumberField(x^2-3);
ZF := Integers(F);
N := Factorization(11*ZF)[1][1];
one, eta := trivial_and_eta(F, N);
for tup in [<[3,3], 0, 4>, <[4,4], 10, 0>] do
  k, d1, deta := Explode(tup);
  for c in [<one, d1>, <eta, deta>] do
    chi, d := Explode(c);
    assert IsCompatibleWeight(chi, k);
    M := HilbertCuspForms(F, N, chi, k);
    assert Dimension(M) eq d1 + deta;
    assert Dimension(HeckeCharacterSubspace(M, chi)) eq d;
  end for;
end for;
