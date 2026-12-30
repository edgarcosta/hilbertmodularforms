// test-time: ~5s
// NewSubspace with a nebentypus whose conductor is divisible by a prime p
// dividing the level to a higher power: the p-oldforms must still be removed.
// Checks dim S(N, chi) = sum over cond(chi) | D | N of d(N/D) * dim S^new(D, chi_D),
// where d counts ideal divisors and chi_D is the character of modulus D inducing
// the same primitive character as chi.
R<x> := PolynomialRing(Rationals());
F<w> := NumberField(x^2-x-1);
ZF := Integers(F);

// the character of modulus D inducing the same primitive character as chi
function restrict_to(chi, D)
  _, m_inf := Modulus(chi);
  return Restrict(chi, D, m_inf);
end function;

function new_dim(N, chi, k)
  return Dimension(NewSubspace(HilbertCuspForms(F, N, restrict_to(chi, N), k)));
end function;

procedure check_formula(N, chi, k)
  cond := Conductor(chi);
  total := &+[#Divisors(N/D) * new_dim(D, chi, k) : D in Divisors(N) | D subset cond];
  assert total eq Dimension(HilbertCuspForms(F, N, chi, k));
end procedure;

// Witness: level (8) = (2)^3, weight [3,3], quadratic chi of conductor (4).
// S((4), chi) has dimension 2 and no oldforms, so the new subspace at (8)
// has dimension 6 - 2*2 = 2. NewSubspace used to return all 6 dimensions.
N := 8*ZF;
k := [3,3];
chis := [c : c in Elements(HeckeCharacterGroup(N, [1,2])) |
         Order(c) eq 2 and IsCompatibleWeight(c, k) and Conductor(c) eq 4*ZF];
assert #chis gt 0;
for chi in chis do
  S := HilbertCuspForms(F, N, chi, k);
  assert Dimension(S) eq 6;
  assert new_dim(4*ZF, chi, k) eq 2;
  Snew := NewSubspace(S);
  assert Dimension(Snew) eq 2;
  assert &+[Dimension(D) : D in NewformDecomposition(Snew)] eq 2;
  check_formula(N, chi, k);
end for;

// More levels p^e with a character whose conductor divides p^(e-1),
// at the ramified prime (sqrt5).
p5 := Factorization(5*ZF)[1][1];
for t in [<p5^2, [3,3]>, <p5^3, [3,3]>] do
  N, k := Explode(t);
  p := Factorization(N)[1][1];
  chis := [c : c in Elements(HeckeCharacterGroup(N, [1,2])) |
           Order(c) gt 1 and IsCompatibleWeight(c, k) and N/Conductor(c) subset p];
  assert #chis gt 0;
  for chi in chis do
    check_formula(N, chi, k);
  end for;
end for;
