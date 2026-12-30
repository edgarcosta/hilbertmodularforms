// Prime level above 31 in the Examples section of Computing with Fourier expansions of Hilbert modular forms.

procedure CheckLevel31Presentation(G, I)
  threads := GetNthreads();
  SetNthreads(16);
  R := Generic(I);
  x := [R.i : i in [1..Rank(R)]];
  assert [WeightedDegree(a) : a in x] eq [2, 2, 2, 6, 6, 6, 6, 6, 6, 10, 10, 10, 10];

  minimal := MinimalBasis(I);
  assert {* WeightedDegree(f) : f in minimal *} eq {* 8^^5, 12^^23, 16^^20, 20^^6 *};

  h := HilbertSeries(I);
  t := Parent(h).1;
  // The subgroup Hilbert series uses t^m for weight 2*m.
  assert h eq Evaluate(HilbertSeries(G), t^2);

  u := x[1] + x[3];
  v := x[4] + x[5] + x[8] + x[9];
  w := x[10] + x[11] + x[12];
  hZero := HilbertSeries(ideal<R | minimal cat [u, v, w]>);
  assert hZero eq (1 - t^2)*(1 - t^6)*(1 - t^10)*h;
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

procedure CheckLevel31Forms(G)
  F := BaseField(G);
  ZF := Integers(F);
  one := 1*ZF;
  omega := F.1;
  sqrt5 := 2*omega - 1;
  pi := 6 + sqrt5;
  N := Level(G);
  assert sqrt5^2 eq 5 and N eq pi*ZF and Norm(N) eq 31;

  M := GradedRingOfHMFs(F, 40);
  M2 := HMFSpace(M, N, [2, 2]);
  eisenstein := EisensteinBasis(HMFSpace(M, one, [2, 2]));
  cusps := CuspFormBasis(M2);
  assert #eisenstein eq 1 and #cusps eq 1 and Dimension(M2) eq 3;
  e := eisenstein[1] / Coefficient(eisenstein[1], one, F!0);
  eAtLevel := Inclusion(e, M2, one);
  ePrime := Inclusion(e, M2, N);
  f := cusps[1] / Coefficient(cusps[1], one);
  assert Coefficient(e, one) eq 120 and 4/DedekindZetaExact(F, -1) eq 120;
  assert Coefficient(f, one, omega/sqrt5) eq 1 and Coefficient(f, N) eq -1;

  S2 := HilbertCuspForms(F, N, [2, 2]);
  assert Dimension(S2) eq 1 and AtkinLehnerOperator(S2, N)[1, 1] eq 1;

  scale := Norm(pi);
  f4 := (eAtLevel - ePrime)*(eAtLevel - scale^2*ePrime) + 3600*(eAtLevel + scale*ePrime)*f;
  assert not IsZero(f4);

  M4 := HMFSpace(M, N, [4, 4]);
  fixed := [];
  basis := EisensteinBasis(M4);
  for pair in MagmaNewformDecomposition(M4) do
    S, chi := Explode(pair);
    forms := Eigenforms(M4, S, chi);
    basis cat:= forms;
    // In parallel weight 4, Magma's Atkin-Lehner operator is Norm(N) times Fricke.
    if AtkinLehnerOperator(S, N) eq Norm(N)*IdentityMatrix(Rationals(), Dimension(S)) then
      fixed cat:= forms;
    end if;
  end for;
  assert &and[Coefficient(g, N) eq -Norm(N)*Coefficient(g, one) : g in fixed];
  // Full rank ensures that the computed Fourier coefficients determine a form in M4.
  assert Rank(CoefficientsMatrix(basis)) eq Dimension(M4);
  assert Rank(CoefficientsMatrix(fixed cat [f4])) eq #fixed;

  P<X, Y> := PolynomialRing(F, 2);
  a := (4 - 3*omega)/5;
  b := (2*omega - 1)/5;
  target := (3*omega - 2)/sqrt5;
  assert target eq 3*a + 4*b;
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
  // The normalized derivatives multiply by the two embeddings of each exponent.
  embeddings := Matrix(P, 2, 2, [a, b, Trace(a) - a, Trace(b) - b]);
  assert MonomialCoefficient(Determinant(embeddings*jacobian), X^3*Y^4) eq -192*sqrt5;
end procedure;

G := LMFDBCongruenceSubgroup("2.2.5.1-31.2-1.1-gl-0");
I := LoadStoredCanonicalRing("2.2.5.1-31.2");
CheckLevel31Presentation(G, I);
CheckLevel31Forms(G);
print "Level 31.2: minimal relations, degree-64 field fibre, " cat
  "Jacobian coefficient -192*sqrt(5), and Fricke checks.";
