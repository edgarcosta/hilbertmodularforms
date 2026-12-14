restr_info := function(f, M, ZF, cf, len)
  trunc := cf[1 .. Min(#cf, len)];
  g := RestrictionToDiagonal(f, M, 1*ZF);
  qe := qExpansion(g, Min(#cf, len) + 1);
  match := &and[Coefficient(qe, i - 1) eq cf[i] : i in [1 .. Min(#cf, len)]];
  return trunc, match;
end function;

nonzero_restrictions := function(M, ZF, NN, k, len)
  out := [];
  H := HeckeCharacterGroup(NN, [1 .. Degree(NumberField(ZF))]);
  for chi in [c : c in Elements(H) | IsCompatibleWeight(c, k)] do
    Mk := HMFSpace(M, NN, k, chi);
    for f in DihedralBasis(Mk) do
      cf := RestrictionToDiagonal(f, M, 1*ZF : AsCoefficients := true);
      if &and[IsZero(c) : c in cf] then continue; end if;
      trunc, match := restr_info(f, M, ZF, cf, len);
      assert match;
      Append(~out, trunc);
    end for;
  end for;
  return out;
end function;

// A nontrivial Hilbert character can induce trivial psi; both restriction paths
// must agree with the classical weight 2 form.
procedure test_qsqrt5_trivial_psi()
  F := QuadraticField(5);
  ZF := Integers(F);
  M := GradedRingOfHMFs(F, 200);
  r19 := nonzero_restrictions(M, ZF, 19*ZF, [1, 1], 6);
  // Twice the newform 19.2.a.a, whose a_1, ..., a_5 in the LMFDB are 1, 0, -2, -2, 3.
  assert [0, 2, 0, -4, -4, 6] in r19;
end procedure;

// Odd classical weight forces nontrivial psi; the classical restriction must
// exist and agree with the raw coefficients.
procedure test_cubic_odd_weight()
  R<x> := PolynomialRing(Rationals());
  F := NumberField(x^3 - 6*x^2 + 5*x - 1);
  ZF := Integers(F);
  assert Discriminant(ZF) eq 49;
  M := GradedRingOfHMFs(F, 200);
  assert #nonzero_restrictions(M, ZF, 19*ZF, [1, 1, 1], 5) gt 0;
end procedure;

test_qsqrt5_trivial_psi();
test_cubic_odd_weight();
