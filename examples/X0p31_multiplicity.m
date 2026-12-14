// Worked example: the multiple fibre of X_0(p31) over Q(sqrt 5) has
// multiplicity m = 2, so P_3 = 2 and P_n = 1 + floor(n/2).
//
// p31 is the prime above 31 of norm 31; Y is the minimal resolution of the
// Baily-Borel model and Y_min its minimal model.  X0p31_plurigenera.m proves
// exactly that p_g = 1, P_2 = 2, kappa = 1, and that |2K_Y| is the pencil
// spanned by Omega^2 and Psi below (Omega spans S_2).  With chi = 2, q = 0 and
// base P^1, the canonical bundle formula gives K_min = (m-1) F_0 for a single
// multiple fibre m F_0, and P_n = 1 + floor(n(m-1)/m).
//
// Argument.  Put s = Psi / Omega^2.  The member Omega^2 of |2K_Y| is
// pi^*((m-2) F_0 + m F_0) plus the fixed part, and Psi is pi^*((m-2) F_0 + F_1)
// plus the same fixed part, for a fibre F_1 disjoint from F_0.  So the polar
// divisor of s is exactly m * pi^*(F_0): every pole multiplicity of s is a
// multiple of m.  The diagonal tau -> (tau, tau) gives a morphism
// X_0(31) -> Y, and the pullback of s is Phi = psi / omega^2, where omega and
// psi are the diagonal restrictions of Omega and Psi (classical forms of weight
// 4 and 8 on Gamma_0(31)).  Pulling back a divisor m D gives m times a divisor,
// so every pole order of Phi on X_0(31) is a multiple of m.
//
// Below, Phi has a single pole, of order 2, at one place of degree 4.  Hence
// m | 2, so m = 2 (m >= 2 because P_2 = 2 forces one multiple fibre).
//
// Everything is exact.  The restrictions are pinned in M_4(Gamma_0(31)) by the
// Sturm bound.  Phi is identified in the function field of X_0(31) by a
// q-expansion identity at the cusp infinity, which is proved by a pole count:
// a modular function whose expansion vanishes to order larger than its number
// of poles is zero.
//
// Written flat (no procedure wrapper): the test runner evaluates this file
// inside an `eval`.

F   := QuadraticField(5);
ZF  := Integers(F);
p31 := Factorization(31*ZF)[2][1];
assert Norm(p31) eq 31;

U, mU := UnitGroup(ZF);
eps := F!mU(U.2);
if not IsTotallyPositive(eps) then eps := eps^2; end if;
ordval := function(nu)
  best := Infinity();
  for k in [-10..10] do
    t := Trace(nu*eps^k);
    if t gt 0 and t lt best then best := t; end if;
  end for;
  return best;
end function;

// precision 200 covers the diagonal restriction through q^12 (> Sturm bound 11)
M  := GradedRingOfHMFs(F, 200);
M2 := HMFSpace(M, p31, [2,2]);
ybasis := EisensteinBasis(M2) cat CuspFormBasis(M2);   // y1, y2 Eisenstein; y3 = Omega
assert #ybasis eq 3;
S4 := CuspFormBasis(HMFSpace(M, p31, [4,4]));

// ---- |2K_Y| in the quadric coordinates y_i y_j (as in X0p31_plurigenera.m) ----
cof  := func< f, nu | Coefficient(Components(f)[1*ZF], nu : InFunDomain := false) >;
val1 := [nu : nu -> a in Coefficients(Components(S4[1])[1*ZF])
              | not IsZero(nu) and ordval(nu) eq 1];
idx   := [<i,j> : j in [i..3], i in [1..3]];            // y1^2, y1y2, y1y3, y2^2, y2y3, y3^2
quads := [ybasis[t[1]]*ybasis[t[2]] : t in idx];
nus := [nu : nu -> a in Coefficients(Components(quads[1])[1*ZF]) | not IsZero(nu)];
Sort(~nus, func< x,y | Trace(x)-Trace(y) >); nus := nus[1..30];
QC := Matrix(F, [[cof(qq, nu) : qq in quads] : nu in nus]);
assert Rank(QC) eq 6;
S4q := [];
for f in S4 do
  ok, c := IsConsistent(Transpose(QC), Vector(F, [cof(f, nu) : nu in nus]));
  assert ok; Append(~S4q, c);
end for;
UpS  := [HeckeOperator(f, p31) : f in S4];
KerS := NullSpace(Transpose(Matrix(F,
          [ [cof(S4[i], val1[1])      : i in [1..#S4]],     // ord >= 2 at cusp inf
            [-cof(UpS[i], val1[1])/31 : i in [1..#S4]] ]))); // ... and at cusp 0
assert Dimension(KerS) eq 2;
pencil := EchelonForm(Matrix(F, [Eltseq(&+[Eltseq(d)[i]*S4q[i] : i in [1..#S4]])
                                 : d in Basis(KerS)]));
// Psi = (y1 - y2)(y1 - 961 y2) + 3600 y1 y3 + 111600 y2 y3,  and  Omega^2 = y3^2
assert pencil eq Matrix(F, [[1, -962, 3600, 961, 111600, 0], [0, 0, 0, 0, 0, 1]]);
psic := [Rationals()!pencil[1][i] : i in [1..6]];

// ---- restrict y1, y2, y3 to the diagonal; pin them in M_4(Gamma_0(31)) ----
Q := Rationals();
P := 600;
R<q> := PowerSeriesRing(Q, P);
M4c := ModularForms(Gamma0(31), 4);
assert PrecisionBound(M4c) le 12;
r := [];
for g in ybasis do
  c := [Q!a : a in RestrictionToDiagonal(g, M, 1*ZF : AsCoefficients := true)];
  assert #c ge 13;
  rg := M4c!(&+[c[i]*q^(i-1) : i in [1..#c]] + O(q^#c));
  assert [Coefficient(qExpansion(rg, #c), i-1) : i in [1..#c]] eq c;
  Append(~r, qExpansion(rg, P));
end for;
om  := r[3];
psi := &+[psic[k]*r[idx[k][1]]*r[idx[k][2]] : k in [1..6]];
assert om ne 0 and psi ne 0;

// ---- X_0(31) as y^2 = f(x), from a basis h1, h2 of S_2(Gamma_0(31)) ----
// x = h1/h2 and y = q dx/dq / h2.  Pole counts of these modular functions (as
// quotients by a form of weight k, at most k*32/12 poles): x <= 5, y <= 16.
S2c := CuspForms(Gamma0(31), 2);
assert Dimension(S2c) eq 2;                              // genus 2: x has degree 2
h := [qExpansion(b, P) : b in Basis(S2c)];
L<qq> := LaurentSeriesRing(Q, P);
x := (L!h[1])/(L!h[2]);
y := qq*Derivative(x)/(L!h[2]);
A := Matrix(Q, [[Coefficient(x^k, n) : n in [-6..60]] : k in [0..6]]
               cat [[Coefficient(y^2, n) : n in [-6..60]]]);
K := Kernel(A);
assert Dimension(K) eq 1;
v := Eltseq(Basis(K)[1]);
PX<X> := PolynomialRing(Q);
fX := &+[(-v[i]/v[8])*X^(i-1) : i in [1..7]];
assert fX eq X^6 - 8*X^5 + 6*X^4 + 18*X^3 - 11*X^2 - 14*X - 3;
// y^2 - f(x) has at most 2*16 + 6*5 = 62 poles
assert Valuation(y^2 - Evaluate(fX, x)) gt 62;
C := HyperellipticCurve(fX);
assert Genus(C) eq 2;                                     // so X_0(31) -> C is an isomorphism

// ---- Phi = psi / omega^2 in the function field: Phi * D(x) = A0(x) + A1(x) y ----
// Phi has at most 2 * 4*32/12 < 22 poles.
Phi := (L!psi)/(L!om)^2;
found := false;
for d in [0..12] do
  cols := [x^k*Phi : k in [0..d]] cat [-x^k : k in [0..d+3]] cat [-x^k*y : k in [0..d]];
  lo := Min([Valuation(c) : c in cols]);
  K := Kernel(Matrix(Q, [[Coefficient(c, n) : n in [lo..lo+400]] : c in cols]));
  if Dimension(K) gt 0 then
    assert Dimension(K) eq 1;
    w  := Eltseq(Basis(K)[1]);
    D  := &+[w[k+1]*X^k : k in [0..d]];
    A0 := &+[w[d+2+k]*X^k : k in [0..d+3]];
    A1 := &+[w[2*d+6+k]*X^k : k in [0..d]];
    found := true;
    break;
  end if;
end for;
assert found;
G := Evaluate(D, x)*Phi - Evaluate(A0, x) - Evaluate(A1, x)*y;
polebound := 22 + 5*Degree(D) + Max(5*Degree(A0), 5*Degree(A1) + 16);
assert Valuation(G) gt polebound;                         // so G = 0 exactly

FF := FunctionField(C);
PhiF := (Evaluate(A0, FF.1) + Evaluate(A1, FF.1)*FF.2)/Evaluate(D, FF.1);
dec := Decomposition(Divisor(PhiF));
poles := [<Degree(pr[1]), -pr[2]> : pr in dec | pr[2] lt 0];
zeros := [<Degree(pr[1]),  pr[2]> : pr in dec | pr[2] gt 0];
printf "Phi = psi/omega^2 on X_0(31): poles (place degree, order) %o, zeros %o\n", poles, zeros;
assert poles eq [<4, 2>] and zeros eq [<8, 1>];

// ---- conclusion ----
m := GCD([pl[2] : pl in poles]);       // m divides this gcd, and m >= 2
assert m eq 2;
P3 := 1 + (3*(m-1)) div m;
assert P3 eq 2;
printf "the multiple fibre has multiplicity m = %o, so P_3 = %o and P_n = 1 + floor(n/2).\n", m, P3;
