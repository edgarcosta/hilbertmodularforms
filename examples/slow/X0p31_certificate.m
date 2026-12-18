// Worked example (SLOW, ~11 min): certificate that the stored presentation
//   Verification/CanonicalRingEquations/2.2.5.1-31.2-gl-0.m
// is the graded ring M = M(Gamma_0(p);Q) of parallel even weight Hilbert modular
// forms for F = Q(sqrt5) and p = (6 + sqrt5), LMFDB label 31.2.
//
// Run manually:
//   magma -b filename:=examples/slow/X0p31_certificate.m exitsignal:='' run_tests.m
//
// The presentation A = Q[x_1..x_13]/I has generators in weights 2^3, 6^6, 10^4
// and minimal relations in weights 8^5, 12^23, 16^20, 20^6.  Lemma hilb-comm-alg
// of the paper gives A = M for a map phi : A -> M once
//   (1) I is contained in ker(phi),
//   (2) Hilb_A = Hilb_M,
//   (3) A is an integral domain, and
//   (4) dim phi(A) = 3.
//
// (1)  Send x1, x2, x3 to e, e', f, where e is the level-1 Eisenstein series of
//   weight 2 (constant term 1), e'(z) = e((6+sqrt5) z), and f spans S_2.  The
//   stored relations of weight 8 are linear in x4..x9, and those of weight 12
//   linear in x10..x13; each system has a unique solution in M_6, resp. M_10,
//   which defines phi on the remaining generators.  For d <= 12 the truncated
//   span of the weight-d monomials in these 13 forms has rank dim M_d, so
//   truncation is injective on M_d and the stored relations of weight <= 12,
//   which vanish to our precision, hold exactly.  Let J be the ideal they
//   generate.  Every stored generator g of I satisfies x1^2 g in J, so
//   e^2 phi(g) = 0, and phi(g) = 0 because M is a domain.  Only weights <= 12
//   are ever needed, so a small precision suffices.
// (2)  The Hilbert series of A agrees with the trace formula.
// (3)  u = x1+x3, v = x4+x5+x8+x9, w = x10+x11+x12 (weights 2, 6, 10) satisfy
//   Hilb_{A/(u,v,w)} = (1-T^2)(1-T^6)(1-T^10) Hilb_A,  a polynomial with value 64
//   at T = 1.  By graded Nakayama, A is free of rank 64 over P = Q[u,v,w], so
//   A embeds in A (x)_P K, K = Frac(P).  On the specialisation (u,v,w) = (1,2,3),
//   a Q-algebra of dimension 64, x2 has an irreducible minimal polynomial of
//   degree 64; by Gauss's lemma A (x)_P K = K[x2] is a field, and A is a domain.
// (4)  e, e', f are algebraically independent (Jacobian criterion).

printf "X_0(p31) over Q(sqrt5): certificate of the stored presentation...\n";
F := LMFDBField("2.2.5.1");  ZF := Integers(F);  w0 := F.1;   // w0^2 = w0 + 1
p := LMFDBIdeal(F, "31.2");
assert p eq (5 + 2*w0)*ZF;                  // = (6 + sqrt5), sqrt5 = 2*w0 - 1

stored := LoadStoredCanonicalRing("2.2.5.1-31.2");
RS := Generic(stored);
gens := Basis(stored);
wts := [2,2,2, 6,6,6,6,6,6, 10,10,10,10];
assert [WeightedDegree(RS.i) : i in [1..Rank(RS)]] eq wts;

// ---- (3) A is a domain: ring theory only ----
u := RS.1 + RS.3;  v := RS.4 + RS.5 + RS.8 + RS.9;  w := RS.10 + RS.11 + RS.12;
HA := HilbertSeries(stored);
T := Parent(HA).1;
Nm := (1 - T^2)*(1 - T^6)*(1 - T^10)*HA;
assert Denominator(Nm) eq 1;
assert HilbertSeries(stored + ideal<RS | u, v, w>) eq Nm;
assert Evaluate(Numerator(Nm), 1) eq 64;
S := PolynomialRing(Rationals(), Rank(RS));
h := hom<RS -> S | [S.i : i in [1..Rank(RS)]]>;
Jsp := ideal<S | [h(g) : g in gens] cat [h(u) - 1, h(v) - 2, h(w) - 3]>;
assert QuotientDimension(Jsp) eq 64;
mp := UnivariateEliminationIdealGenerator(Jsp, 2);
assert Degree(mp) eq 64 and IsIrreducible(mp);
printf "  (3) free of rank 64 over Q[u,v,w]; irreducible specialisation: A is a domain\n";

// ---- (1), algebra: the relations of weight <= 12 cut out I after inverting x1 ----
J := ideal<RS | [g : g in gens | WeightedDegree(g) le 12]>;
assert J subset stored;
assert forall{g : g in gens | RS.1^2*g in J};
printf "  (1a) x1^2 * I is contained in the ideal of the relations of weight <= 12\n";

// ---- weight-2 forms ----
prec := 300;
M := GradedRingOfHMFs(F, prec);
M2 := HMFSpace(M, p, [2, 2]);
assert Dimension(M2) eq 3 and #CuspFormBasis(M2) eq 1;
E := EisensteinBasis(HMFSpace(M, 1*ZF, [2, 2]))[1];
E := E / Coefficient(E, 1*ZF, F!0);
e  := Inclusion(E, M2, 1*ZF);
ep := Inclusion(E, M2, p);                  // e((6 + sqrt5) z)
f  := CuspFormBasis(M2)[1];  f := f / Coefficient(f, 1*ZF);
xs := [* e, ep, f *];

// ---- (4) dim phi(A) = 3 ----
assert AlgebraicallyIndependent([e, ep, f]);
printf "  (4) e, e', f are algebraically independent: dim phi(A) = 3\n";

// ---- (1), forms: solve for x4..x13 and check the relations ----
MonForm := function(m, xs)
  ex := Exponents(m);
  g := false;
  for i in [1..#ex] do
    if ex[i] gt 0 then
      t := xs[i]^ex[i];
      g := g cmpeq false select t else g*t;
    end if;
  end for;
  return g;
end function;

Eval := function(r, xs)
  g := false;
  for tm in Terms(r) do
    t := LeadingCoefficient(tm)*MonForm(Monomial(RS, Exponents(tm)), xs);
    g := g cmpeq false select t else g + t;
  end for;
  return g;
end function;

// the weight-d relations, linear in the generators U of weight k, as a linear
// system for the coordinates of those generators in the basis Bk of M_k
Solve := function(xs, U, Bk, d, k)
  rels := [r : r in gens | WeightedDegree(r) eq d];
  forms := []; consts := [];
  for r in rels do
    cof := [* false : j in U *];
    cst := false;
    for tm in Terms(r) do
      c := LeadingCoefficient(tm); m := Monomial(RS, Exponents(tm));
      ex := Exponents(m);
      inU := [j : j in [1..#U] | ex[U[j]] gt 0];
      if #inU eq 0 then
        t := c*MonForm(m, xs);
        cst := cst cmpeq false select t else cst + t;
      else
        assert #inU eq 1 and ex[U[inU[1]]] eq 1;
        j := inU[1];
        t := c*MonForm(ExactQuotient(m, RS.U[j]), xs);
        cof[j] := cof[j] cmpeq false select t else cof[j] + t;
      end if;
    end for;
    cols := [];
    for j in [1..#U] do
      cj := cof[j] cmpeq false select 0*xs[1]^((d - k) div 2) else cof[j];
      for b in [1..#Bk] do Append(~cols, cj*Bk[b]); end for;
    end for;
    if cst cmpeq false then cst := 0*xs[1]^(d div 2); end if;
    Append(~forms, cols); Append(~consts, cst);
  end for;
  A := VerticalJoin([Transpose(Matrix(Rationals(), CoefficientsMatrix(forms[i]))) : i in [1..#rels]]);
  b := VerticalJoin([Transpose(Matrix(Rationals(), CoefficientsMatrix([consts[i]]))) : i in [1..#rels]]);
  ok, X, K := IsConsistent(Transpose(A), -Transpose(b));
  return ok, X, Dimension(K);
end function;

B6 := Basis(HMFSpace(M, p, [6, 6]));
ok, X, kd := Solve(xs, [4..9], B6, 8, 6);
assert ok and kd eq 0;
for j in [1..6] do Append(~xs, &+[X[1, (j-1)*#B6 + b]*B6[b] : b in [1..#B6]]); end for;
B10 := Basis(HMFSpace(M, p, [10, 10]));
ok, X, kd := Solve(xs, [10..13], B10, 12, 10);
assert ok and kd eq 0;
for j in [1..4] do Append(~xs, &+[X[1, (j-1)*#B10 + b]*B10[b] : b in [1..#B10]]); end for;
printf "  (1b) weight-8 and weight-12 relations determine x4..x13 uniquely\n";

for d in [2..12 by 2] do
  Md := HMFSpace(M, p, [d, d]);
  mons := MonomialsOfWeightedDegree(RS, d);
  C := Matrix(Rationals(), CoefficientsMatrix([MonForm(m, xs) : m in mons]));
  assert Rank(C) eq Dimension(Md);
end for;
assert forall{g : g in gens | WeightedDegree(g) gt 12 or IsZero(Eval(g, xs))};
printf "  (1c) truncation is injective on M_d for d <= 12; relations of weight <= 12 hold\n";
printf "  (1)  hence I is contained in ker(phi)\n";

// ---- (2) Hilbert series against the trace formula ----
assert HilbertSeriesSanityCheck(M, p, [stored]);
printf "  (2) Hilbert series agrees with the trace formula\n";

printf "PASSED: the stored presentation is M(Gamma_0(p31))\n";
