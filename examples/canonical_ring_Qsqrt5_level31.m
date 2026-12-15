// Prime level above 31 in the Examples section of Computing with Fourier expansions of Hilbert modular forms.

procedure CheckLevel31Presentation(G, equations)
  threads := GetNthreads();
  SetNthreads(16);
  R := Universe(equations);
  x := [R.i : i in [1..Rank(R)]];
  assert [WeightedDegree(a) : a in x] eq [2, 2, 2, 6, 6, 6, 6, 6, 6, 10, 10, 10, 10];
  assert #equations eq 136;

  lower := [f : f in equations | WeightedDegree(f) le 18];
  J18 := ideal<R | lower>;
  J20 := ideal<R | equations>;
  minimal := MinimalBasis(J20);
  assert {* WeightedDegree(f) : f in minimal *} eq {* 8^^5, 12^^23, 16^^20, 20^^6 *};
  weight20 := [f : f in minimal | WeightedDegree(f) eq 20];

  coordinateIdeal := ideal<R | x[1..9]>;
  assert &and[f in coordinateIdeal : f in lower];
  h18 := HilbertSeries(J18);
  h20 := HilbertSeries(J20);
  hIntersection := h20 + HilbertSeries(coordinateIdeal) - HilbertSeries(J20 + coordinateIdeal);
  // J18 lies in the intersection, whose Hilbert series comes from the exact sequence for two ideals.
  assert h18 eq hIntersection;
  H := PowerSeriesRing(Rationals(), 21);
  assert Coefficient(H!h18, 20) eq 202;
  t := Parent(h20).1;
  // The subgroup Hilbert series uses t^m for weight 2*m.
  assert h20 eq Evaluate(HilbertSeries(G), t^2);
  assert &and[f notin J18 : f in weight20];
  assert &and[x[i]*f in J18 : i in [1..3], f in weight20];

  P := PolynomialRing(Rationals(), 4);
  restrict := hom<R -> P | [P!0 : i in [1..9]] cat [P.i : i in [1..4]]>;
  quadrics := [restrict(f) : f in weight20];
  assert &and[TotalDegree(f) eq 2 : f in quadrics];
  assert HilbertPolynomial(ideal<P | quadrics>) eq 4;

  u := x[1] + x[3];
  v := x[4] + x[5] + x[8] + x[9];
  w := x[10] + x[11] + x[12];
  hZero := HilbertSeries(ideal<R | minimal cat [u, v, w]>);
  assert hZero eq (1-t^2)*(1-t^6)*(1-t^10)*h20;
  assert Degree(Denominator(hZero)) eq 0 and Evaluate(hZero, 1) eq 64;
  // By graded Nakayama and the Hilbert series equality, lifts of a quotient basis form a free basis.

  fibreIdeal := ideal<R | minimal cat [u-1, v-2, w-3]>;
  assert QuotientDimension(fibreIdeal) eq 64;
  fibre := quo<R | fibreIdeal>;
  charpoly := CharacteristicPolynomial(RepresentationMatrix(fibre.2));
  // A monic factorization over Q(u,v,w) would specialize by Gauss's lemma.
  assert Degree(charpoly) eq 64 and IsIrreducible(charpoly);
  SetNthreads(threads);
end procedure;

procedure CheckLevel31WeightTwo(G)
  F := BaseField(G);
  ZF := Integers(F);
  one := 1*ZF;
  omega := F.1;
  sqrt5 := 2*omega - 1;
  N := Level(G);
  assert sqrt5^2 eq 5 and N eq (6 + sqrt5)*ZF and Norm(N) eq 31;

  M := GradedRingOfHMFs(F, 40);
  M2 := HMFSpace(M, N, [2, 2]);
  eisenstein := EisensteinBasis(HMFSpace(M, one, [2, 2]));
  cusps := CuspFormBasis(M2);
  assert #eisenstein eq 1 and #cusps eq 1 and Dimension(M2) eq 3;
  e := eisenstein[1] / Coefficient(eisenstein[1], one, F!0);
  ePrime := Inclusion(e, M2, N);
  f := cusps[1] / Coefficient(cusps[1], one);

  P<X, Y> := PolynomialRing(Rationals(), 2);
  a := (4 - 3*omega)/5;
  b := (2*omega - 1)/5;
  target := 3*a + 4*b;
  // A positive exponent i*a+j*b has i>0 by trace and j>0 at the embedding with sqrt5>0.
  // Thus only the indicated rectangle can contribute, and 0 <= nu <= target bounds the norm.
  nonnegative := func<nu | nu eq 0 or IsTotallyPositive(nu)>;
  terms := [<i, j, nu> : i in [0..3], j in [0..4] |
    nonnegative(nu) and nonnegative(target-nu) where nu is i*a+j*b];
  assert IsTotallyPositive(target) and Norm(target)*Discriminant(ZF) eq 11;
  eXY, ePrimeXY, fXY := Explode([
    &+[P!Coefficient(g, one, term[3])*X^term[1]*Y^term[2] : term in terms]
    : g in [* e, ePrime, f *]
  ]);
  jacobian := Matrix(P, 2, 2, [
    P.j*(ePrimeXY*Derivative(g, j) - g*Derivative(ePrimeXY, j))
    : j in [1..2], g in [eXY, fXY]
  ]);
  assert MonomialCoefficient(Determinant(jacobian), X^3*Y^4) eq 960;
end procedure;

G := LMFDBCongruenceSubgroup("2.2.5.1-31.2-1.1-gl-0");
equations := eval (Read("Verification/CanonicalRingEquations/2.2.5.1-31.2-gl-0.m") cat "return eqns;");
CheckLevel31Presentation(G, equations);
CheckLevel31WeightTwo(G);
print "Q(sqrt(5)), Gamma0(31.2) has minimal relation counts 5, 23, 20, 6, a degree-64 field fibre, and weight-2 Jacobian coefficient 960.";
