// Definite method with a nebentypus of order > 2: the twist factor.
//
// twist_factor in ModFrmHil/definite.m lifted det(c_y) where it needed a lift
// of det(c_y)^-1 mod N.  The resulting extra factor psi(det(c_y))^2 is
// invisible for quadratic characters, which is all def_vs_indef_neb.m tests.
// For characters of higher order it gave wrong spaces.  The twist was not a
// homomorphism on stabilizers, so the dimension depended on the random
// choices in the definite method: at level (9) with a cubic character of
// conductor (9), Dimension returned 1 or 2.  At level (22) with a character of
// order 5 the dimension was stable but wrong (3 instead of 12).
//
// We check that the dimension does not depend on the random seed, nor on the
// spaces computed before it.  We also cross-check against the indefinite
// method ramified at the prime (2), as in def_vs_indef_neb.m.  Both backends use the same convention for the
// character, so the Hecke polynomials agree directly.

import "ModFrmHil/diamond.m" : HeckeCharacterSubspace;

F := QuadraticField(5);
ZF := Integers(F);

procedure test_seed_independence_level9(F, N, chi)
  original_seed, original_step := GetSeed();
  dims := {};
  for seed in [1, 4] do
    SetSeed(seed);
    Include(~dims, Dimension(HilbertCuspForms(F, N, chi, [2, 2])));
  end for;
  SetSeed(original_seed, original_step);
  assert dims eq {2};
end procedure;

N9 := 9*ZF;
H9 := HeckeCharacterGroup(N9, [1, 2]);
chi9 := [c : c in Elements(H9) | Order(c) eq 3 and Conductor(c) eq N9][1];
test_seed_independence_level9(F, N9, chi9);

procedure test_level9_after_other_spaces(F, N9, chi9)
  original_seed, original_step := GetSeed();
  N18 := 18*Integers(F);
  H18 := HeckeCharacterGroup(N18, [1, 2]);
  chi18 := [c : c in Elements(H18) | Order(c) eq 3 and Conductor(c) eq N9][1];
  // Other spaces computed first consume random choices and fill caches on F.
  for seed in [1..3] do
    SetSeed(seed);
    _ := Dimension(HilbertCuspForms(F, N9, chi9^2, [2, 2]));
    _ := Dimension(HilbertCuspForms(F, N18, chi18, [2, 2]));
    assert Dimension(HilbertCuspForms(F, N9, chi9, [2, 2])) eq 2;
  end for;
  SetSeed(original_seed, original_step);
end procedure;

test_level9_after_other_spaces(F, N9, chi9);

// --- definite vs indefinite: the qq-new part of the definite space ---
procedure CrossCheck(N, qq, chi, dim)
  ord := Order(chi);
  Mdef := HilbertCuspForms(F, N, chi, [2, 2]);
  Sdef := HeckeCharacterSubspace(Mdef, chi);
  assert IsDefinite(Mdef);
  assert Dimension(Sdef) eq dim;

  B := QuaternionAlgebra(qq, [InfinitePlaces(F)[1]]);
  Gamma := FuchsianGroup(MaximalOrder(B));
  _, K0 := Splittings(B);
  // the indefinite code needs the values of chi in the Hecke matrix field
  K := OptimizedRepresentation(Compositum(AbsoluteField(K0), CyclotomicField(ord)));
  lower_level := N / qq;
  chi_ind := Restrict(chi, lower_level, [1, 2]);
  lower_space := HilbertCuspForms(F, lower_level, chi_ind, [2, 2]);
  lower_dim := Dimension(HeckeCharacterSubspace(lower_space, chi_ind));
  assert lower_dim eq 2;

  E := CyclotomicField(ord);
  EX := PolynomialRing(E);
  primes := [pp : pp in PrimesUpTo(30, F) | Norm(N + pp) eq 1];
  assert #primes ge 4;
  for pp in primes do
    cd := EX!CharacteristicPolynomial(HeckeOperator(Sdef, pp));
    ci := EX!CharacteristicPolynomial(
            HeckeMatrix2(Gamma, lower_level, pp, [2, 2], chi_ind : HeckeMatrixField := K));
    issq, sq := IsSquare(ci);
    assert issq;
    assert Degree(sq) gt 0;
    if pp eq primes[1] then
      // The (2)-old space has two copies of the lower-level space.
      assert dim eq 2*lower_dim + Degree(sq);
    end if;
    assert IsDivisibleBy(cd, sq);
  end for;
end procedure;

// order 3, conductor (9), level (18) = (2)(9)
N := 18*ZF;
H := HeckeCharacterGroup(N, [1, 2]);
CrossCheck(N, 2*ZF, [c : c in Elements(H) | Order(c) eq 3 and Conductor(c) eq 9*ZF][1], 8);

// order 5, conductor (11), level (22) = (2)(11)
N := 22*ZF;
H := HeckeCharacterGroup(N, [1, 2]);
CrossCheck(N, 2*ZF, [c : c in Elements(H) | Order(c) eq 5 and Conductor(c) eq 11*ZF][1], 12);
