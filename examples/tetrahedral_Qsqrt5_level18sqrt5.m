// A tetrahedral weight-one Hilbert modular form over F = Q(sqrt 5) and its
// description as a twisted base change.
//
// Level N = (18 sqrt5) (norm 1620).  The nebentypus chi is the totally odd
// character of conductor N and order 6 with
//   chi((1-3s)/2) = zeta^4,  chi((-1-3s)/2) = zeta^-4,  chi(-2s-1) = zeta^-2,
// where s = sqrt5 and zeta = zeta_12.
//
// Hecke stability (dividing S_2(N) by the weight-one Eisenstein series
// E_1(chi^-1, 1) and imposing stability at the prime above 2) gives a
// 45-dimensional space V of weight-one quotients containing S_1(N, chi).
//
// Let g be the classical newform 1620.1.l.b, of weight 1, with character of
// order 4 and conductor 5 and projective image S_4.  Embed its coefficient
// field Q(i) by i -> -zeta^3.  Put psi = chi^2, of order 3, and
// h = BC(g) (x) psi.
//
// What this file checks, at precision 200 (ideals of norm <= 200):
//   1. chi exists and is unique, primitive of conductor N, and totally odd.
//   2. psi = chi^2 has conductor (18) and psi o sigma = psi^-1, where sigma
//      generates Gal(F/Q).  Its cubic field lies in the Galois closure L of
//      g's projective quartic x^4-x^3+6x^2-6x+6.
//      The paper's octic is the compositum of this quartic field with F.
//   3. chi^3 = chi_g o Nm, checked on generators of the ray class group mod
//      90*oo1*oo2, which contains the moduli of both sides.  Since
//      chi_g^2 o Nm = 1 (chi_g^2 is the character of F/Q), this says that
//      h has character psi^2 * (chi_g o Nm) = chi.
//   4. Exactly one element of V satisfies all of (for ideals of norm <= 181,
//      the range of Table 1):
//        a(1) = 1;
//        a(n) = a_h(n) for n prime to 30;
//        a(bn) = a(b) a_h(n) for b supported above 2, 3, 5.
//      This element is multiplicative up to norm 200, and a(p^e) = a(p)^e at
//      the primes above 2, 3, 5.
//   5. Its traces are those of Table 1 of the paper.
//   6. Its projective Frobenius orders match the residue degrees of the
//      octic at every unramified prime of norm <= 200.
//   7. A_5 is excluded, and so are dihedral and S_4 images (an F_2 rank-5
//      matrix).  The traces at the two primes above 11 differ, so f is not a
//      base change from Q.
//
// At 2 and 3, projective inertia is cyclic and the determinant of g is
// unramified, so inertia acts by mu and mu^-1.
// Their ratio mu^2 has the same kernel on inertia as psi, since projective
// inertia has order 3 and meets the Klein four group trivially.
// At 2, neither character is trivial, so conductor exponent 2 forces both to
// be tame and hence of odd order.
// They are therefore psi and psi^-1, and twisting by psi gives 1 and psi^2,
// of total exponent 1.
//
// Let eta(n) = KroneckerSymbol(-3, Norm(n)), unramified at all finite primes
// away from 3.
// At 3, up to inversion, mu is psi or eta*psi, since eta is the unique
// nontrivial quadratic character of inertia.
// The forms h and h (x) eta have inertia characters (1, psi^2) and (eta,
// eta*psi^2) in some order.
// Since psi has exponent 2 and eta has exponent 1, these pairs give exponents
// 2 and 3, respectively.
//
// At 5, g has conductor exponent 1 and ramified determinant, so inertia acts
// by 1 and chi_g.
// Restricting to the inertia subgroup of index 2 over F reduces the order of
// chi_g from 4 to 2.
// Both psi and eta are unramified there, so the exponent stays 1.
//
// Exactly one of h and h (x) eta therefore has level N and lies in V by
// cyclic base change (Langlands) and check 3.
// Its normalized coefficients satisfy the equations of check 4, with its own
// coefficients in place of a_h, by multiplicativity at coprime ideals.
// The equations for h (x) eta have no solution in V, so check 4 identifies
// the paper's eigenform f with h.
// In particular the field cut out by P(rho_f) is L, and Gal(L/F) = A_4.
//
// The coefficients of g are as in the LMFDB (mf_hecke_nf for 1620.1.l.b).
// They can be regenerated with Pari/GP:
//   G = znstar(1620,1); mf = mfinit([1620,1,[G,[27,1,0]]],0);
//   eig = mfeigenbasis(mf); mfcoefs(eig[2], 200)
// The search for this form was started in Abhijit Mudigonda's a4-form.m.
//
// Runs in about a minute.

F<s> := QuadraticField(5);
ZF := Integers(F);
K<z> := CyclotomicField(12);
N := 18*s*ZF;
PREC := 200;
B := 181;          // the conditions use ideals of norm <= B, the range of Table 1

p11a := ((1-3*s)/2)*ZF; p11b := ((-1-3*s)/2)*ZF; p19a := (-2*s-1)*ZF;

function Chi()
  H := HeckeCharacterGroup(N, [1,2]);
  cs := [c : c in Elements(H) | Order(c) eq 6 and IsCompatibleWeight(c, [1,1])
         and K!c(p11a) eq z^4 and K!c(p11b) eq z^-4 and K!c(p19a) eq z^-2];
  assert #cs eq 1;
  c := cs[1];
  assert Conductor(c) eq N and IsPrimitive(c);
  assert IsGamma1EisensteinWeight(c, 1);       // totally odd
  return c;
end function;

// ---- the classical form g = 1620.1.l.b ----
PT<T> := PolynomialRing(Rationals());
G := [[7,T-1],[11,1],[13,0],[17,-T+1],[19,-T],[23,T+1],[29,-T],[31,1],[37,0],
      [41,1],[43,0],[47,0],[53,-T-1],[59,-T],[61,0],[67,T-1],[71,-1],[73,T+1],
      [79,0],[83,0],[89,T],[97,0],[101,-1],[103,T+1],[107,-T+1],[109,T],
      [113,-T-1],[127,T-1],[131,1],[137,0],[139,T],[149,0],[151,1],[157,0],
      [163,-T-1],[167,T-1],[173,T+1],[179,T],[181,-1],[191,-1],[193,0],
      [197,0],[199,0]];
A49 := -T;                                     // a_49(g)
I := -z^3;                                     // the embedding i -> -zeta^3

ag := func<p | Evaluate(PT![x : x in G | x[1] eq p][1][2], I)>;
// chi_g(7) = a_7^2 - a_49; chi_g has conductor 5 and 7 = 2 mod 5.
CHIG2 := ag(7)^2 - Evaluate(A49, I);
chig := func<n | CHIG2^[k : k in [0..3] | (2^k - n) mod 5 eq 0][1]>;
// coefficients of BC(g) at primes of F prime to 30
function BC(pp)
  p := Minimum(pp);
  return Norm(pp) eq p select ag(p) else ag(p)^2 - 2*chig(p);
end function;

// ---- Table 1 of the paper ----
TABLE := [
 <(-3*s+1)/2, -z^2>, <(-3*s-1)/2, z^2-1>, <-2*s-1, -z^3+z>, <-2*s+1, -z>,
 <(s+11)/2, -z^3+z>, <(-s+11)/2, -z>, <(-5*s-1)/2, z^2-1>, <(-5*s+1)/2, -z^2>,
 <(s+13)/2, -z^2>, <(-s+13)/2, z^2-1>, <F!7, K!0>, <(7*s-3)/2, -z>,
 <(7*s+3)/2, -z^3+z>, <(7*s-1)/2, K!0>, <(7*s+1)/2, K!0>, <(s-17)/2, -z^2+1>,
 <(s+17)/2, z^2>, <4*s+1, K!0>, <4*s-1, K!0>, <(s-19)/2, z^3-z>,
 <(s+19)/2, z>, <(9*s+1)/2, -z^2+1>, <(9*s-1)/2, z^2>, <(s-21)/2, z>,
 <(s+21)/2, z^3-z>, <(s-23)/2, -z^2>, <(s+23)/2, z^2-1>, <s-12, z^3-z>,
 <s+12, z>, <(11*s+3)/2, K!0>, <(11*s-3)/2, K!0>, <(11*s+1)/2, z^2-1>,
 <(11*s-1)/2, -z^2>, <F!13, 2*z^3>, <6*s-1, z^3-z>, <6*s+1, z>,
 <(s-27)/2, -z^2+1>, <(s+27)/2, z^2> ];

// projective order from u = a^2/chi(p) (Buzzard-Lauder, Lemma 1)
function ProjOrder(a, c)
  u := a^2/c;
  case u:
    when 4: return 1;
    when 0: return 2;
    when 1: return 3;
    when 2: return 4;
  end case;
  error "unexpected u", u;
end function;

procedure test_character_relation(chi, psi)
  // chi^3 = chi_g o Nm, equivalently psi^2 * (chi_g o Nm) = chi:
  // compare on generators of Cl(90 oo1 oo2)
  R, mR := RayClassGroup(90*ZF, [1,2]);
  gens := []; S := sub<R | >;
  for pp in PrimesUpTo(2000, F : coprime_to := 30*ZF) do
    x := pp @@ mR;
    if x notin S then Append(~gens, pp); S := sub<R | S, x>; end if;
    if S eq R then break; end if;
  end for;
  assert S eq R;
  assert forall{pp : pp in gens | K!chi(pp)^3 eq chig(Norm(pp))};
  assert forall{pp : pp in gens | K!psi(pp)^2 * chig(Norm(pp)) eq K!chi(pp)};
end procedure;

octic := PT![20,-30,5,5,6,-7,4,-3,1];

procedure test_psi_field(psi)
  // the cubic field cut out by psi lies in the projective field L of g
  R, mR := RayClassGroup(18*ZF, [1,2]);
  test := [pp : pp in PrimesUpTo(PREC, F) | Gcd(Norm(pp), 30) eq 1];
  E := 0;
  for U in Subgroups(R : Quot := [3]) do
    Q, q := quo<R | U`subgroup>;
    A := AbelianExtension(Inverse(q)*mR);
    if Conductor(A) ne 18*ZF then continue; end if;
    OA := MaximalOrder(NumberField(A));
    if forall{pp : pp in test | (#Decomposition(OA, pp) eq 3) eq (K!psi(pp) eq 1)} then
      E := OptimizedRepresentation(AbsoluteField(NumberField(A)));
      break;
    end if;
  end for;
  assert E cmpne 0;
  quartic := T^4-T^3+6*T^2-6*T+6;
  assert IsIsomorphic(NumberField(octic), Compositum(NumberField(quartic), F));
  L := OptimizedRepresentation(NumberField(DefiningPolynomial(SplittingField(quartic))));
  assert Degree(L) eq 24 and IsSubfield(F, L);
  assert Degree(Compositum(L, E)) eq 24;
  // Since F is unramified at 2 and 3, these indices give the orders of
  // projective inertia over F.
  OL := MaximalOrder(L);
  assert forall{p : p in [2, 3] | RamificationIndex(Decomposition(OL, p)[1][1]) eq 3};
end procedure;


procedure test_quadratic_quotients(chi, psi)
  // residue symbols of -1, (1+s)/2, 2, 3, s at the primes in rows 1,2,3,5,7
  // of Table 1, all of projective order 3: rank 5 over F_2
  units := [F!-1, (1+s)/2, F!2, F!3, s];
  primes := [((-3*s+1)/2)*ZF, ((-3*s-1)/2)*ZF, (-2*s-1)*ZF, ((s+11)/2)*ZF, ((-5*s-1)/2)*ZF];
  rows := [];
  for pp in primes do
    assert ProjOrder(K!psi(pp)*BC(pp), K!chi(pp)) eq 3;
    k, mk := ResidueClassField(pp);
    Append(~rows, [IsSquare(mk(u)) select 0 else 1 : u in units]);
  end for;
  M := Matrix(GF(2), rows);
  assert Rank(M) eq 5;
end procedure;

chi := Chi();
psi := chi^2;
assert Order(psi) eq 3 and Conductor(psi) eq 18*ZF;
// psi o sigma = psi^-1; e.g. psi is zeta^4, zeta^8 at the primes above 11
assert forall{pp : pp in PrimesUpTo(PREC, F : coprime_to := 30*ZF) |
              K!psi(Conjugate(pp)) eq K!psi(pp)^-1};
assert K!psi(((1+3*s)/2)*ZF) eq z^4 and K!psi(((1-3*s)/2)*ZF) eq z^8;
test_character_relation(chi, psi);
test_psi_field(psi);
test_quadratic_quotients(chi, psi);

// ---- identification inside the Hecke-stable space V (top level, so that the
// local functions below can see chi and psi) ----
M := GradedRingOfHMFs(F, PREC);
Mk := HMFSpace(M, N, [1,1], chi);
V := HeckeStabilityCuspBasis(Mk : stable_only := true, Proof := false);
assert #V eq 45;
ids := [nn : nn in Ideals(M) | nn ne 0*ZF];
A := Matrix(K, [[K!Coefficient(v, nn) : nn in ids] : v in V]);
assert Rank(A) eq #V;
idx := func<nn | Index(ids, nn)>;

function hval(nn)
  v := K!1;
  for fa in Factorization(nn) do
    pp, e := Explode(fa);
    a1 := K!psi(pp)*BC(pp); c := K!chi(pp);
    seq := [K!1, a1];
    for j in [2..e] do Append(~seq, a1*seq[j] - c*seq[j-1]); end for;
    v *:= seq[e+1];
  end for;
  return v;
end function;

coprime := [nn : nn in ids | Gcd(Norm(nn), 30) eq 1 and Norm(nn) le B];
bads := [bb : bb in ids | bb ne 1*ZF and
         forall{fa : fa in Factorization(bb) | Gcd(Norm(fa[1]), 30) ne 1}];
function conditions(D)
  rows := []; rhs := [];
  for nn in coprime do
    v := hval(nn)*KroneckerSymbol(D, Norm(nn));
    r := [K!0 : _ in ids]; r[idx(nn)] := 1;
    Append(~rows, r); Append(~rhs, v);
    for bb in bads do
      if nn ne 1*ZF and Norm(bb*nn) le B then
        r := [K!0 : _ in ids]; r[idx(bb*nn)] := 1; r[idx(bb)] := -v;
        Append(~rows, r); Append(~rhs, K!0);
      end if;
    end for;
  end for;
  assert #rows eq 66;
  return A*Transpose(Matrix(K, rows)), Vector(K, rhs);
end function;

C, rhs := conditions(-3);
assert not IsConsistent(C, rhs);
C, rhs := conditions(1);
ok, x, ker := IsConsistent(C, rhs);
assert ok and Dimension(ker) eq 0;
h := x*A;
a := func<nn | h[idx(nn)]>;

// bad primes: roots of unity, a(p^e) = a(p)^e
assert a(2*ZF) eq -z^3 and a(3*ZF) eq z^3 and a(s*ZF) eq z^3;
assert forall{bb : bb in bads |
       a(bb) eq &*[a(fa[1])^fa[2] : fa in Factorization(bb)]};
// multiplicativity on coprime pairs
assert forall{<m,n> : m in ids, n in ids |
       Norm(m*n) gt PREC or Gcd(m, n) ne 1*ZF or a(m*n) eq a(m)*a(n)};
// Table 1, and the two primes above 11 have different traces
assert forall{e : e in TABLE | a(e[1]*ZF) eq e[2]};
assert a(p11a) ne a(p11b);
// A_5 excluded: every u lies in Q(zeta_12), which does not contain sqrt5
assert not IsSquare(K!5);

// projective orders vs residue degrees of the octic over F
P<y> := PolynomialRing(F);
fac := Factorization(P!octic);
assert #fac eq 2 and Degree(fac[1][1]) eq 4;
K4 := ext<F | fac[1][1]>;
O4 := MaximalOrder(K4);
for pp in [pp : pp in ids | IsPrime(pp) and Gcd(Norm(pp), 30) eq 1] do
  degs := Sort([Degree(d[1]) : d in Decomposition(O4, pp)]);
  r := ProjOrder(a(pp), K!chi(pp));
  assert degs eq [[1,1,1,1], [2,2], [1,3]][r];
end for;
