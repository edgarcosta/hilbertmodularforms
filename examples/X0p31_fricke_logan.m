// Worked example: the Fricke involution on X_0(p31) over Q(sqrt 5) acts on the
// elliptic fibration by translation by a 2-torsion section, and the Jacobian of
// the fibration is the K3 surface of Logan [Res. Number Theory 11 (2025),
// art. 57, Prop. 4.44], whose Atkin-Lehner quotient fibration I_3 + 10 I_2 + I_1
// (op. cit., after Prop. 4.41) we recover.
//
// Setting.  F = Q(w), w^2 = w + 1, sqrt5 = 2w - 1, p = (6 + sqrt5) = (5 + 2w)
// (LMFDB 31.2), Gamma = Gamma_0(p), Y the minimal resolution of X = Proj M(Gamma).
// Logan works with the conjugate prime (6 - sqrt5), which gives an isomorphic
// surface.  M_2(Gamma) = <e, e', f>: e the level-one Eisenstein series with
// constant term 1, e'(z) = e((6 + sqrt5) z), f the newform with a_(1) = 1.  The
// fibration is tau = Psi / (960 f^2) with
//     Psi = (e - e')(e - 961 e') + 3600 e f + 111600 e' f,
// and its singular fibres are I_6 + I_2 + 2 I_4 + 8 I_1 and a double fibre at
// tau = oo (slow/X0p31_elliptic_fibres.m, X0p31_multiplicity.m).
//
// (1) W acts on each smooth fibre by translation.  Let W be the Fricke
// involution, normalised so that W^2 = 1 on forms; then W e = 31 e' and
// W e' = e / 31, and on the newform W f = -U_p f.  We check a_p(f) = -1, so
// W f = f.  Substituting, W Psi = Psi, so tau is W-invariant and W preserves every
// fibre.  The holomorphic 2-form of Y is omega = f dz1 dz2 (p_g = 1), and
// W^* omega = (f|W) dz1 dz2 = omega.  Near a smooth fibre F_t (t finite) write
// omega = d tau ^ eta; as W^* tau = tau, W^* eta restricts on F_t to eta|F_t,
// a nonzero holomorphic differential.  An automorphism of a genus-one curve
// preserving its differential is a translation, and W has order 2 and is not
// the identity, so W acts on the generic fibre as translation by a 2-torsion
// point: a 2-torsion section P of the Jacobian fibration J -> P^1.
//
// (2) Where P meets each fibre.  On an I_n fibre, translation by P either
// rotates the cycle by n/2 (free; quotient fibre I_{n/2}) or acts as -1 on each
// component (fixing the n nodes; resolved quotient fibre I_{2n}); on I_1 only
// the latter occurs.  J is a K3 surface (chi = 2), and a torsion section has
// height 0: 2 chi + 2 P.O = sum of local contributions.  With P rotating the
// I_6, I_2 and both I_4, the contributions are 3/2 + 1/2 + 1 + 1 = 4 = 2 chi,
// with P.O = 0.  The resolved quotient Y / W then has fibres I_3 + I_1 + 2 I_2
// + 8 I_2 = I_3 + 10 I_2 + I_1, as found by Logan, and the fixed points of W
// are the nodes of the eight I_1 fibres: Logan's 8 isolated fixed points.
//
// (3) Logan's K3 surface E : y^2 = x^3 + a(t) x^2 + b(t) x (Prop. 4.44) has
// the same singular fibres, and under tau = (495 t - 525) / (3 - t) its
// functional invariant equals ours, so E is the Jacobian of Y -> P^1 (up to a
// constant quadratic twist).  The unique Moebius map is solved for below.
//
// (4) The twist is trivial: E is the Jacobian over Q.  Two elliptic curves over
// Q(tau) with the same non-constant j differ by a quadratic twist d(tau); at a
// place where d has odd valuation the twist changes the fibre type (I_n <->
// I_n^*), and here the fibre types agree everywhere (tau = oo is smooth on both
// sides), so d = c g(tau)^2 with c in Q^*.  Specialising at tau = 1: the
// Jacobian over Q of our fibre (the genus-one model of
// slow/X0p31_elliptic_fibres.m, keeping its leading constant) is isomorphic
// over Q to Logan's curve at t = (3 tau + 525)/(tau + 495), and j <> 0, 1728,
// so c is a square.
//
// Our j(tau) is read from WorkInProgress/X0p31_j_invariant.m, which records
// the output of slow/X0p31_elliptic_fibres.m in the coordinate s = 960 tau.
//
// Written flat (no procedure wrapper): the runner evaluates this file in `eval`.

// ---- (1) the Fricke involution on weight 2 ----
F := LMFDBField("2.2.5.1");  ZF := Integers(F);  w := F.1;
p := LMFDBIdeal(F, "31.2");
assert p eq (5 + 2*w)*ZF;                     // (6 + sqrt5), sqrt5 = 2w - 1
M := GradedRingOfHMFs(F, 100);
M2 := HMFSpace(M, p, [2, 2]);
f := CuspFormBasis(M2)[1];
assert #CuspFormBasis(M2) eq 1 and Dimension(M2) eq 3;
f := f / Coefficient(f, 1*ZF);
assert Coefficient(f, p) eq -1;               // U_p f = -f, so W f = -U_p f = f

Q := Rationals();
Y3<y1, y2, y3> := PolynomialRing(Q, 3);       // y1 = e, y2 = e', y3 = f
Psi := (y1 - y2)*(y1 - 961*y2) + 3600*y1*y3 + 111600*y2*y3;
Wy := hom< Y3 -> Y3 | [31*y2, y1/31, y3] >;
assert Wy(Wy(y1)) eq y1 and Wy(Wy(y2)) eq y2;  // W^2 = 1
assert Wy(Psi) eq Psi and Wy(y3^2) eq y3^2;    // tau = Psi/(960 f^2) is W-invariant

// ---- (2) the 2-torsion section: heights and the quotient fibration ----
contr := func< n, a | a*(n - a)/n >;           // I_n, P meets component a
ours := [<6, 3>, <2, 1>, <4, 2>, <4, 2>] cat [<1, 0> : i in [1..8]];
chi := 2;
assert &+[contr(c[1], c[2]) : c in ours] eq 2*chi;   // height of P is 0, P.O = 0
quot := {* (c[2] eq 0) select 2*c[1] else c[1] div 2 : c in ours *};
assert quot eq {* 3, 1 *} join {* 2^^10 *};          // I_3 + 10 I_2 + I_1
assert &+[c[1] : c in ours | c[2] eq 0] eq 8;        // fixed points of W
assert &+[c : c in quot] eq 24;                      // e of the resolved quotient

// ---- (3) Logan's K3 surface is the Jacobian of our fibration ----
Qt<t> := PolynomialRing(Q);  Kt := FieldOfFractions(Qt);
a := -43*t^4 + 86*t^3 + 11*t^2 - 38*t + 5;
b := 496*t^8 - 1984*t^7 + 1488*t^6 + 1984*t^5 - 1488*t^4 - 992*t^3;
jE := Kt!(256*(a^2 - 3*b)^3) / Kt!(b^2*(a^2 - 4*b));
Delta := 16*b^2*(a^2 - 4*b);
assert Degree(Delta) eq 24;                     // smooth fibre at t = oo
fE := Factorization(Delta);
assert {* <Degree(g[1]), g[2]> : g in fE *} eq {* <1, 6>, <1, 2>, <2, 4>, <8, 1> *};
assert <t, 6> in fE and <t - 2, 2> in fE and <t^2 - t - 1, 4> in fE;

jdat := Read("WorkInProgress/X0p31_j_invariant.m");
Ns := eval (jdat cat "\nreturn Ns;");
Ds := eval (jdat cat "\nreturn Ds;");
jY := Kt!Evaluate(Qt!Eltseq(Ns), 960*t) / Kt!Evaluate(Qt!Eltseq(Ds), 960*t);   // j(tau)
fY := Factorization(Denominator(jY));
assert <t + 175, 6> in fY and <t - 465, 2> in fY and <t^2 + 30*t - 45855, 4> in fY;

// the unique Moebius map t -> tau with I_6 -> -175, I_2 -> 465 and the I_4 pair
// to the I_4 pair (four conditions on three parameters)
A<al, be, ga, de, lam> := PolynomialRing(Q, 5);
Au<u> := PolynomialRing(A);
num := al*u + be;  den := ga*u + de;
qq := num^2 + 30*num*den - 45855*den^2;
eqs := [be + 175*de, (2*al + be) - 465*(2*ga + de)] cat Coefficients(qq - lam*(u^2 - u - 1));
assert Dimension(ideal< A | eqs cat [de, ga - 1] >) eq -1;     // de <> 0
sol := RadicalDecomposition(ideal< A | eqs cat [de - 1] >);
assert #sol eq 1;
assert GroebnerBasis(sol[1]) eq [al - 165, be + 175, ga + 1/3, de - 1, lam - 20480];
mu := (495*Kt.1 - 525) / (3 - Kt.1);           // = (165 t - 175)/(1 - t/3)
jYmu := Evaluate(Numerator(jY), mu) / Evaluate(Denominator(jY), mu);
assert jE eq jYmu;
o8E := [g[1] : g in fE | Degree(g[1]) eq 8][1];
o8Y := [g[1] : g in fY | Degree(g[1]) eq 8][1];
assert Numerator(Evaluate(o8Y, mu)) mod o8E eq 0;
assert Evaluate(Denominator(mu), 3) eq 0;      // t = 3 goes to tau = oo, the double fibre

// ---- (4) the twist is trivial: E is the Jacobian over Q ----
// pencil F1 - t' F2 of slow/X0p31_elliptic_fibres.m, coefficients in
// [x1^2, x1*x2, x1, x2^2, x2, 1] with x3 = f = 1; t' = (lam1 s + mu1)/(lam2 s + mu2), s = 960 tau
c1 := [-7271/133171200, 3497351/66585600, -7271/36992, -6987431/133171200, -225401/36992, -92551/9248];
c2 := [-9169/11097600, 4410289/5548800, -27507/9248, -8811409/11097600, -852717/9248, -228051/2312];
tau0 := 1;
s0 := 960*tau0;
told := (c1[1]*s0 + c1[6])/(c2[1]*s0 + c2[6]);
J0 := LoadStoredCanonicalRing("2.2.5.1-31.2");
RJ := Generic(J0);
P12<X5,X6,X7,X8,X9,X10,X11,X12,X13, X1,X2,X4> := PolynomialRing(Q, 12, "elim", 9);
hJ := hom< RJ -> P12 | [X1, X2, P12!1, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13] >;
mm := [X1^2, X1*X2, X1, X2^2, X2, P12!1];
F1 := &+[c1[i]*mm[i] : i in [1..6]];  F2 := &+[c2[i]*mm[i] : i in [1..6]];
Jel := EliminationIdeal(ideal< P12 | [hJ(g) : g in Basis(J0)] cat [F1 - told*F2] >, 9);
Q3<x1,x2,x4> := PolynomialRing(Q, 3);
gg := [hom< P12 -> Q3 | [Q3|0,0,0,0,0,0,0,0,0, x1, x2, x4] >(g) : g in Basis(Jel)];
cs := [g : g in gg | Degree(g, x4) eq 0];  q2 := [g : g in gg | Degree(g, x4) eq 2];
cf := Coefficients(q2[1], x4);
Wq := NormalForm(cf[2]^2 - 4*cf[3]*cf[1], ideal< Q3 | cs[1] >);     // fibre: y^2 = Wq on the conic cs[1] = 0
R2<ra, rb> := PolynomialRing(Q, 2);
Ph<PA, PB, PC> := ProjectiveSpace(Q, 2);
Cc := Conic(Ph, Homogenization(Evaluate(hom< Q3 -> R2 | [ra, rb, R2!0] >(cs[1]), [PA, PB]), PC));
assert HasRationalPoint(Cc);
par := Parametrization(Cc);  feq := DefiningEquations(par);
S1 := CoordinateRing(Ambient(Domain(par)));
PH<AA, BB, CC> := PolynomialRing(Q, 3);
Wh := Homogenization(hom< Q3 -> PH | [AA, BB, PH!0] >(Wq), CC, 16);
Px := PolynomialRing(Q);
numW := hom< S1 -> Px | [Px.1, 1] >(hom< PH -> S1 | [S1!feq[1], S1!feq[2], S1!feq[3]] >(Wh));
facW, uW := Factorization(numW);
hq := uW * &*[Px | g[1]^(g[2] mod 2) : g in facW];      // y^2 = numW = (square) * hq over Q
assert Degree(hq) in [3, 4];
JY := Jacobian(GenusOneModel(hq));
tL := (3*tau0 + 525)/(tau0 + 495);
EL := EllipticCurve([0, Evaluate(a, tL), 0, Evaluate(b, tL), 0]);
assert jInvariant(JY) eq jInvariant(EL) and not jInvariant(EL) in {Q | 0, 1728};
assert IsIsomorphic(JY, EL);
