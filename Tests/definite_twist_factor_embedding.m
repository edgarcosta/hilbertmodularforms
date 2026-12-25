// The definite method must embed the character values in the Hecke matrix
// field the same way as the weight matrices. Over Q(sqrt 5) with a character of
// order 5 the weight base field K and Q(zeta_5) share sqrt 5, and Magma's
// coercion of zeta_5 into their compositum sent sqrt 5 to the opposite root
// from StrongCoerce. In weight [2,4] the space computed was then that of chi^2:
// the traces at the two primes of norm 11 were exchanged.
//
// Expected values from the trace formula: Trace(HMFSpace(G, N, [2,4], chi), P).

R<x> := PolynomialRing(Rationals());
F := NumberField(x^2 - 5);
ZF := Integers(F);
N := (F.1*ZF)^3;
assert Norm(N) eq 125;
H := HeckeCharacterGroup(N, [1, 2]);
// chi and chi^-1 are characterized by Re(chi(2) + chi(2)^-1) = 2cos(2pi/5) > 0,
// chi^2 and chi^-2 by 2cos(4pi/5) < 0.
re := func<c | Real(ComplexField(20)!(c(2*ZF) + c(2*ZF)^-1))>;
chis := [c : c in Elements(H) | Order(c) eq 5];
chi := [c : c in chis | re(c) gt 0][1];
chi2 := [c : c in chis | re(c) lt 0][1];
P := ideal<ZF | 4 + F.1>;
Q := ideal<ZF | 4 - F.1>;
f := x^4 + 9*x^3 + 2511*x^2 - 72171*x + 793881;
g := x^4 + 9*x^3 + 1186*x^2 - 19096*x + 116281;

M := HilbertCuspForms(F, N, chi, [2, 4]);
assert Dimension(M) eq 7;
assert MinimalPolynomial(Trace(HeckeOperator(M, P))) eq f;
assert MinimalPolynomial(Trace(HeckeOperator(M, Q))) eq g;

// chi^2 gives the conjugate answer
M := HilbertCuspForms(F, N, chi2, [2, 4]);
assert MinimalPolynomial(Trace(HeckeOperator(M, P))) eq g;
assert MinimalPolynomial(Trace(HeckeOperator(M, Q))) eq f;
