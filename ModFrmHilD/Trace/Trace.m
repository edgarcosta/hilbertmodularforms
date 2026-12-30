declare verbose HMFTrace, 3;

import "EmbeddingNumbers.m": local_square;


///////////////////////////////////////////////////
//                                               //
//                 Trace Formula                 //
//                                               //
///////////////////////////////////////////////////


///////////////////////////////// ModFrmHilD: Trace //////////////////////////////////////////////

// In nonparallel weight the trace lies in L = F(zeta_m), m the order of the
// values of chi (L = F when m <= 2). L = F[x]/(f), f the factor of the m-th
// cyclotomic polynomial over F that has exp(2*pi*i/m) as a root at the first
// real place v_1: the trace's value is then its image under the embedding of L
// that is v_1 on F and sends zeta_m to exp(2*pi*i/m), as for CyclotomicField.
// Returns L and the map from ZK, the field of values of chi, to L.
function nonparallel_coefficient_field(F, ZK)
  if Type(ZK) eq FldRat or Degree(ZK) eq 1 then
    return F, func<x | F!(Rationals()!x)>;
  end if;
  m := CyclotomicOrder(ZK);
  if not assigned F`NonparallelCoefficientFields then
    F`NonparallelCoefficientFields := AssociativeArray();
  end if;
  if not IsDefined(F`NonparallelCoefficientFields, m) then
    v1 := RealPlaces(F)[1];
    C := ComplexField(100);
    z := Exp(2*Pi(C)*C.1/m);
    PF := PolynomialRing(F);
    fs := [f[1] : f in Factorization(PF!CyclotomicPolynomial(m))];
    f := [g : g in fs | Abs(&+[C!Evaluate(c, v1) * z^(i-1) : i->c in Coefficients(g)]) lt 10^-50];
    assert #f eq 1;
    L := Degree(f[1]) eq 1 select F else ext<F | f[1]>;
    zL := Degree(f[1]) eq 1 select -Coefficient(f[1], 0) else L.1;
    F`NonparallelCoefficientFields[m] := <L, zL>;
  end if;
  L, zL := Explode(F`NonparallelCoefficientFields[m]);
  // ZK = CyclotomicField(m), whose elements are polynomials in zeta_m
  return L, func<x | &+[L | c * zL^(i-1) : i->c in Eltseq(ZK!x)]>;
end function;

intrinsic Trace(Mk::ModFrmHilD, mm::RngOrdIdl : precomp := false) -> RngElt
  {Finds the trace of Hecke Operator T(mm) on Mk}

  // Initialize
  k := Weight(Mk);
  NN := Level(Mk);
  F := BaseField(Mk);
  ZF := Integers(F);
  C := ClassGroupReps(F);
  H := CoprimeClassGroupRepresentatives(Mk);
  chi := Character(Mk)^(-1);
  m := Conductor(chi);
  ZK := Parent(chi)`TargetRing; // Coefficient ring

  // If mm = 0 then return 0
  if IsZero(mm) then
    return ZK ! 0;
  end if;

  // requirements
  // Characters of conductor > 1 weight each embedding by chi
  // (CharacterEmbeddingNumberOverUnitIndex), which also handles the primes
  // dividing both mm and the level.
  // Nonparallel weight: the trace is an element of F(zeta_m), read at the first
  // real place of F (nonparallel_coefficient_field), so F must be Galois; and
  // T(mm) depends on the generator of mm unless every totally positive unit is
  // a square.
  if #Set(k) ne 1 then
    require IsGalois(F) and NarrowClassNumber(F) eq ClassNumber(F):
      "Nonparallel weights need F Galois with every totally positive unit a square";
    require #{x mod 2 : x in k} eq 1: "Nonparallel weights must have a single parity";
    ZK := nonparallel_coefficient_field(F, ZK);
  end if;

  // The formula below does not see the signs of chi at the real places. When
  // chi_v(-1) differs from (-1)^k at some real place the space is zero, but the
  // formula returned the value for the other sign (wrong whenever h < h+, e.g.
  // Q(sqrt 3) in weight [4,4] with the narrow class character).
  if not IsGamma1EisensteinWeight(Character(Mk), k) then
    return ZK ! 0;
  end if;

  // Compute Trace[ T(mm) * P(aa) ] over representatives aa for the class group
  // For a character of conductor > 1 the diamond operators are taken at the
  // representatives H[aa] coprime to the level, on which chi is evaluated too.
  // In nonparallel weight the values of chi are mapped into the coefficient field.
  if #Set(k) eq 1 then
    chival := func<x | chi(x)>;
  else
    _, toL := nonparallel_coefficient_field(F, Parent(chi)`TargetRing);
    chival := func<x | toL(chi(x))>;
  end if;
  if m ne 1*ZF then
    Tr := (1/#C) * &+[ chival( H[aa] ) * TraceProduct(Mk, mm, H[aa] : precomp := precomp ) : aa in C ];
  else
    Tr := (1/#C) * &+[ chival( H[aa] ) * TraceProduct(Mk, mm, aa : precomp := precomp ) : aa in C ];
  end if;

  // Correction factor for the Eisenstein series in weight (2,...,2)
  Tr +:= CorrectionFactor(Mk, mm);

  return Tr;
end intrinsic;




function precomp_embedding_number_over_unit_index(M, data, NN, aa)
  // key is an Aut(F)-conjugate of the square class of t^2 - 4*n.
  // M`Automorphisms[c] sends key to that class and the stored discriminant to that of ZK.
  F := BaseField(M);
  ZF := Integers(M);
  NNfact := Factorization(NN);
  t, n, key, c := Explode(data);
  // w = 2 * [ZK^* : ZF^*].
  h, w, DD := Explode(ClassNumbersPrecomputation(M)[key]);
  f := M`Automorphisms[Integers()!c];
  DD := ZF!!f(DD);
  D := t^2 - 4*n;
  hw := h / w;
  ff := Sqrt((D*ZF)/DD);

  conductorsum := 0;
  for bb in Divisors(ideal<ZF | ff * aa^(-1)>) do
    term := Norm(bb) * (&*([1] cat [1 - local_square(F, D, pp[1]) * Norm(pp[1])^(-1) :
      pp in Factorization(bb) | Valuation(DD, pp[1]) eq 0]));
    for pair in NNfact do
      pp, e := Explode(pair);
      f := Valuation(bb, pp);
      g := Valuation(DD, pp);
      A := (g eq 0) select local_square(F, D, pp) else 0;
      term *:= OptimalEmbeddings(e, 2*f, g, A, pp);
    end for;
    conductorsum +:= term;
  end for;

  embeds := hw * conductorsum;

  return embeds;
end function;



// The weight factor Norm(D_{k-2}) of an elliptic term, where
// sum_j D_j T^j = 1/(1 - t*T + n*T^2). WeightFactor gives the generating series
// for even k only (HilbertSeriesCusp counts even weights), so odd weights
// compute it here.
// D_{k-1}(t, n) = (rho^(k-1) - rhobar^(k-1)) / (rho - rhobar), rho and rhobar
// the roots of x^2 - t*x + n.
function weight_polynomial(n, t, k)
  Dm2, Dm1 := Explode([Parent(t) | 1, t]);  // D_0, D_1
  if k eq 2 then return Dm2; end if;
  for j in [2..k-2] do
    Dm2, Dm1 := Explode([Dm1, t*Dm1 - n*Dm2]);
  end for;
  return Dm1;
end function;

// For F Galois, the automorphisms tau_i of F with v_1 o tau_i = v_i, the v_i
// the real places of F in order.
function place_automorphisms(F)
  if not assigned F`PlaceAutomorphisms then
    places := RealPlaces(F);
    auts := [hom<F -> F | r[1]> : r in Roots(DefiningPolynomial(F), F)];
    taus := [];
    for v in places do
      target := Evaluate(F.1, v);
      i := [j : j in [1..#auts] | Abs(Evaluate(auts[j](F.1), places[1]) - target) lt 10^-10];
      assert #i eq 1;
      Append(~taus, auts[i[1]]);
    end for;
    F`PlaceAutomorphisms := taus;
  end if;
  return F`PlaceAutomorphisms;
end function;

// The trace of an element with characteristic polynomial x^2 - t*x + n at
// every real place on the weight representation, which at the i-th place is
// det^(m_i) tensor Sym^(k_i - 2) with m_i = (Max(k) - k_i)/2 (IsArithmeticWeight).
// In parallel weight this is Norm(D_{k-1}(t, n)). In nonparallel weight it is
// prod_i v_i(n^(m_i) D_{k_i - 1}(t, n)), returned as the element of F (Galois)
// whose image under the first real place v_1 it is.
function weight_factor(n, t, k)
  if #Set(k) eq 1 then
    return Norm(weight_polynomial(n, t, k[1]));
  end if;
  F := NumberField(Parent(t));
  taus := place_automorphisms(F);
  k0 := Max(k);
  return &*[taus[i](F!(n^((k0 - k[i]) div 2) * weight_polynomial(n, t, k[i]))) : i in [1..#k]];
end function;

///////////////////////////////// ModFrmHilD: TraceProduct ////////////////////////////////////////////

intrinsic TraceProduct(Mk::ModFrmHilD, mm::RngOrdIdl, aa::RngOrdIdl : precomp := false) -> RngElt
  {Computes Trace[ T(mm) * P(aa) ] where T(mm) is the mth hecke operator and P(aa) is the diamond operator}

  // Preliminaries
  M := Parent(Mk);
  NN := Level(Mk);
  k := Weight(Mk);
  chi := Character(Mk);
  ZF := Integers(M);
  ZK := Parent(chi)`TargetRing;
  if #Set(k) ne 1 then
    // nonparallel weight: the trace is an element of F(zeta_m) (see Trace)
    ZK, toL := nonparallel_coefficient_field(NumberField(ZF), ZK);
  end if;
  BPrimes := [ p[1] : p in Factorization(mm) | Valuation(NN,p[1]) gt 0 ]; // Bad Primes

  // If mm * aa^2 is not narrowly principal then return 0
  mmaa := mm * aa^2;
  if not IsNarrowlyPrincipal(mmaa) then
    return ZK ! 0;
  end if;

  /* The implementation below with Baa and IsBad(t) allows the diamond operator to work with bad primes.
  If this breaks, we can instead pick representative of the class group that are coprime
  to the level of the space and then change the IsBad(t) to record whether Valuation(t,pp) gt 0 */
  Baa := AssociativeArray(); // Store valuations of aa so as not to recompute
  for pp in BPrimes do
    Baa[pp] := Valuation(aa,pp);
  end for;

  // Function: Given an integral element t, check if the ideal t*ZF contains any bad primes
  function IsBad(t)
    ans := false;
    for pp in BPrimes do
      if Valuation(t,pp) gt Baa[pp] then
        ans := true;
        break;
      end if;
    end for;
    return ans;
  end function;

  // A character of conductor > 1 weights each embedding by its value there, which
  // depends on (t, n) and not only on t^2 - 4n: skip the precomputation.
  finite_chi := Conductor(chi) ne 1*ZF;
  if finite_chi then
    precomp := false;
  end if;

  // Index for summation
  Indexforsum := precomp select TracePrecomputationByIdeal(M,mm)[aa] else IndexOfSummation(M, mm, aa);

  Sumterm := ZK ! 0;
  for data in Indexforsum do
    t, n := Explode(data);
    wk := weight_factor(n, t, k); // Weight Factor
    // Embedding numbers
    if precomp then
      emb := precomp_embedding_number_over_unit_index(M, data, NN, aa);
      emb := t eq 0 select emb else 2*emb; // Factor of 2 accounts for x^2 +/- bx + a.
    elif finite_chi then
      emb := CharacterEmbeddingNumberOverUnitIndex(BaseField(M), ZF!t, ZF!n, NN, chi : DiamondIdeal := aa);
    else
      emb := EmbeddingNumberOverUnitIndex(M, data, NN, aa);
    end if;
    // Adjust for bad primes; the character-weighted count already keeps only
    // the roots that are units at them
    if #BPrimes ne 0 and not finite_chi then
      emb := IsBad(t) select 0 else 1/2^(#BPrimes) * emb;
    end if;
    if #Set(k) ne 1 then
      emb := toL(emb);
    end if;
    Sumterm +:= wk * emb;
  end for;

  Sumterm := (-1)^Degree(ZF)*Sumterm;

  // Trace is Constant term + Sum term
  if #BPrimes ne 0 then
    tr := Sumterm;
  elif #Set(k) ne 1 then
    tr := toL(ConstantTerm(Mk,mmaa)) + Sumterm;
  else
    tr := ConstantTerm(Mk,mmaa) + Sumterm;
  end if;

  // Rescale Diamond Operator by Norm of aa
  tr *:= 1 / Norm(aa) ^ (Max(k)-2);

  return tr;
end intrinsic;


/////////////////////////////// ModFrmHilD: HilberSeriesCusp /////////////////////////////////////////

intrinsic HilbertSeriesCusp(M::ModFrmHilDGRng, NN::RngOrdIdl : prec:=false) -> RngSerPowElt
  { returns the hilbert series for the dimension of the space of cusp forms of level NN }

  R<T> := PowerSeriesRing(Rationals());
  F := BaseField(M);
  ZF := Integers(M);
  require Order(NN) eq ZF : "level must belong to the maximal order of F";
  n := Degree(F);
  Disc := Discriminant(ZF);
  h := ClassNumber(F);

  // for consistency with the rest of the code for trace formulas
  mm := 1*ZF; // hecke operator
  aa := 1*ZF; // diamond operator

  // list of pairs (u,t) that we will sum over
  // FIXME maybe do (u,t) and (u,-t) in one go
  vprintf HMFTrace : "Computing index of summation...";
  vtime HMFTrace:
  pairs := IndexOfSummation(M, mm, aa);

  // degree(1/T^2) + degree(\sum_{k \in 2Z_>0} (k-1)^n T^k) + #pairs*degree(sum D_k)
  // the denominator of sum D_k has degree 2n and numerator at most 2n-1
  degree := 2 + (4*(n + 1)) + 2*2^n*#pairs;
  if prec cmpeq false then
    prec := 2*degree + 1 + 20; // for sanity check later on
    reconstruct := true;
  else
    reconstruct := false;
  end if;

  // Correction term for weight 2
  res := (-1)^(n+1) * NarrowClassNumber(M)*T^2;

  // Constant term
  B := h * Norm(NN) * Abs(DedekindZetaExact(F,-1)) / 2^(n-1);
  B *:= &*( [1] cat [1 + Norm(p[1])^(-1) : p in Factorization(NN)] );
  res +:= B*R!([(k mod 2 eq 0 and k gt 0) select (k-1)^(n) else 0 : k in [0..prec]]);
  res +:= O(T^(prec + 1));


  done := Set([]);
  for pair in pairs do
  //for pair in IndexOfSummation(M, mm, aa) do
    t, u := Explode(pair);
    if [-t, u] in done then continue; end if;
    // account for (u, t) and (u, -t)
    Include(~done, pair);
    mult := t ne 0 select 2 else 1;
    // C(u,t)
    C := EmbeddingNumberOverUnitIndex(M, [t, u], NN, aa);
    vprintf HMFTrace : "ConductorSum: <%o, %o> %o\n", u, t, C;
    vprintf HMFTrace : "WeightFactor: <%o, %o> %o\n", u, t, WeightFactor(u, t, prec);
    res +:= (-1)^n * mult * C * WeightFactor(u, t, prec);
  end for;
  if reconstruct then
    R<X> := PolynomialRing(Rationals());
    b, num, den := RationalReconstruction(R!AbsEltseq(res), X^(prec + 1), prec div 2, prec div 2);
    assert b;
    assert Degree(num) + Degree(den) le degree;
    return num/den;
  else
    return res;
  end if;
end intrinsic;

intrinsic HilbertSeries(M::ModFrmHilDGRng, NN::RngOrdIdl : prec:=false) -> RngSerPowElt
  {The Hilbert series of M at level NN, with one constant per narrow ideal class.
  The parameter prec (default false) is unused.
  See also HilbertSeriesCusp}
  // Hilbert Series for Cusp Space
  ans := HilbertSeriesCusp(M, NN : prec:=false);
  R<X> := Parent(ans);
  // Compute the dimension of the Eisenstein Series
  Mk := HMFSpace(M,NN,[2 : i in [1..Degree(Order(NN))]]);
  n := NumberOfCusps(Mk);
  ans +:= n/(1-X^2);
  ans -:= n - NarrowClassNumber(M);
  return ans;
end intrinsic;

///////////////////////////////////////////////////
//                                               //
//       Subroutines for the Trace Formula       //
//                                               //
///////////////////////////////////////////////////



///////////////////////////////////////////////////
//                                               //
//              Helper Functions                 //
//                                               //
///////////////////////////////////////////////////


// Weightfactor
intrinsic WeightFactor(u::RngElt, t::RngElt, prec::RngIntElt) -> RngElt
  { Returns a generating series for the weight factor }
  // \sum D_k T^k = 1/(1 - t*T + u*T^2)
  // returns \sum_{k <= prec} Norm(D_{k-2}) T^{k}
  res := [1, t] cat [Parent(t) | 0 : _ in [0..prec-2 + 1]];
  rm2 := res[1];
  rm1 := res[2];
  for k in [3..prec-1] do
    rm2, rm1 := Explode([rm1, t*rm1 - u*rm2]);
    res[k] := rm1;
  end for;
  R<T> := PowerSeriesRing(Rationals());
  return T^2*R![i mod 2 eq 1 select Norm(elt) else 0: i->elt in res] + O(T^(prec + 1));
end intrinsic;


// Constant Term
intrinsic ConstantTerm(Mk::ModFrmHilD, mm::RngOrdIdl) -> RngElt
  {Constant term for Summation}

  // check mm = aa^2 where aa is principal
  boo, aa := IsSquare(mm);
  if boo then
    boo := IsPrincipal(aa);
  end if;
  // If checks fail - return 0
  if not boo then
    return 0;
  end if;

  // Preliminaries
  M := Parent(Mk);
  NN := Level(Mk);
  k := Weight(Mk);
  F := BaseField(Mk);
  ZF := Integers(Mk);
  n := Degree(F);
  Disc := Discriminant(ZF);
  h := ClassNumber(F); // This needs to be stored

  // Constant term
  C0 := h * Norm(NN) * Abs(DedekindZetaExact(F,-1)) / 2^(n-1); // Thanks for Zeta(F,-1)!
  C0 *:= &*[ i-1 : i in k ];
  C0 *:= &*( [1] cat [1 + Norm(p[1])^(-1) : p in Factorization(NN)] );
  C0 *:= Norm(aa) ^ ( Max(k) - 2 ); // Normalization factor: Norm(mm)^((k0-2)/2), k0 = Max(k), also for odd k
  // The scalar b with (b) = aa acts as the diamond operator <aa>, by chi(aa).
  // chi has conductor 1, so on principal ideals it only sees the signs of b:
  // it is 1 in even weight (signature) but can be -1 in odd weight.
  // Evaluate the primitive character: aa need not be coprime to the level,
  // where chi itself, defined modulo the level, would give 0.
  C0 *:= AssociatedPrimitiveCharacter(Character(Mk))(aa);

  return C0;
end intrinsic;




// Correction Factor
intrinsic CorrectionFactor(Mk::ModFrmHilD, mm::RngOrdIdl) -> Any
  {Correction factor for parallel weight 2}

  /* Flag:
  - check for parallel weight 2, and
  - character chi factors through map a -> a^2 from Cl(F) -> Cl+(F) */
  if not TraceCorrectionFactorFlag(Mk) then
    return 0;
  end if;

  // Preliminaries
  M := Parent(Mk);
  C := NarrowClassGroup(M);
  mC := NarrowClassGroupMap(M);
  chi := Character(Mk)^(-1);
  NN := Level(Mk);
  F := BaseField(M);
  ZF := Integers(F);
  n := Degree(F);

  // Requirements: mm must be a square in the narrow class group ( otherwise CorrectionFactor = 0 ).
  // Find square root in Cl+(F)
  A := (mm)@@mC;
  boo := true;
  for i in C do
    if 2*i eq A then
      mm0 := mC(i);
      mm0 *:= CoprimeRepresentative(mm0,NN); // ensure coprime to level
      boo := false;
      break;
    end if;
  end for;

  // No square root - return 0
  if boo then
    return 0;
  end if;

  //////////////// Computing trace on the Eisenstein Space //////////////////

  // 2-torsion subgroup. FIXME: Should this be stored to field F?
  hplustwo := #[i : i in C | 2*i eq C!0 ];

  // Write mm = Good * Bad where (Good, NN) = 1
  Bad := &*([1*ZF] cat [ p[1]^Valuation(mm,p[1]) : p in Factorization(NN) ]);
  Good := mm / Bad;

  // Correction Factor
  X := Norm(Bad) * &+[ Norm(aa) : aa in Divisors(Good) ];
  X *:= (-1)^(n+1) * hplustwo * chi(mm0);

  return X;
end intrinsic;



//////////////////////////////////////////////////////////
//                                                      //
//      Index of Summation for Trace Formulas           //
//                                                      //
//////////////////////////////////////////////////////////

// Index of Summation for Product
/* Returns representatives for all of the CM-extensions of the form x^2 +/- tx + nu where n
is totally positive generator for the fractional ideal representing the Hecke operator and
u comes form a set of representative for the totally positive units modulo squares. */

intrinsic IndexOfSummation(M::ModFrmHilDGRng, mm::RngOrdIdl, aa::RngOrdIdl : precomp := false) -> SeqEnum
  {Computes all a,b for which x^2 + bx + a is used in the summation for T(mm) and P(aa)}
  // Preliminaries
  F := BaseField(M);
  ZF := Integers(M);
  _<x> := PolynomialRing(ZF);
  U, mU := UnitGroup(ZF);
  Ugens := [mU(u) : u in Generators(U)];

  // Totally positive units mod squares
  vprintf HMFTrace: "Computing TotallyPositiveUnits...";
  TotallyPositiveUnits := [];
  for v in CartesianPower([0,1],#Ugens) do
    unitelt := &*[Ugens[i]^v[i] : i in [1..#Ugens]];
    if IsTotallyPositive(unitelt) then
      Append(~TotallyPositiveUnits,unitelt);
    end if;
  end for;
  vprintf HMFTrace: "Done %o\n", #TotallyPositiveUnits;

  vprintf HMFTrace, 2: "Reducing modulo totally positive units...";
  // Finding a totally positive generator for mm
  bool, a := IsNarrowlyPrincipal(mm*aa^2);
  require bool : Sprintf("Ideal %o is not narrowly principal", IdealOneLine(mm));
  a, _ := FunDomainRep(M, a);
  a := IsCoercible(ZF, a) select ZF!a else a;
  vprintf HMFTrace, 2: "Done\n";

  vprintf HMFTrace, 2: "Computing Indexforsum...";
  // Looping over all totally positive generators of the form au for u a totally positive unit mod squares
  Indexforsum := [[b,a*u] : b in IdealCMExtensions(M,a*u,aa), u in TotallyPositiveUnits];
  vprintf HMFTrace, 2: "Done\n";

  // Non precomputed version - adjusted to contain both x^2 - bx + au and x^2 + bx + au.
  if not precomp then
    Indexforsum cat:= [ [-i[1], i[2]] : i in Indexforsum  | i[1] ne 0 ];
  end if;

  return Indexforsum;
end intrinsic;


intrinsic IdealCMExtensions(M::ModFrmHilDGRng, a::RngElt, aa::RngOrdIdl) -> SeqEnum
  {Computes all elements b satifying b^2 << 4a, but only yields one of +/-b}
  vprintf HMFTrace, 2: "IdealCMExtensions(M, %o, %o)\n", a, aa;
  F := BaseField(M);
  ZF := Integers(M);
  places := Places(M);
  // half of hypercube with sides 2sqrt(a).
  LBs := [-2*Sqrt(Evaluate(a,place)) : place in places];
  UBs := [2*Sqrt(Evaluate(a,place)) : place in places];
  LBs[#LBs] := 0;
  /*
  XLB := -2*Sqrt(Evaluate(a,places[1]));
  YLB := 0;
  XUB := 2*Sqrt(Evaluate(a,places[1]));
  YUB := 2*Sqrt(Evaluate(a,places[2]));
  */
  // vprintf HMFTrace, 3: "computing ElementsInABox(M, aa, %o, %o, %o, %o)...", XLB, YLB, XUB, YUB;
  vprintf HMFTrace, 3: "computing ElementsInAHyperCube(M, aa, %o, %o)...", LBs, UBs;
  // vtime HMFTrace, 3: T := ElementsInABox(M, aa, XLB, YLB, XUB, YUB);
  vtime HMFTrace, 3: T := ElementsInAHyperCube(M, aa, LBs, UBs);
  T := [ i : i in T | i^2-4*a ne 0]; // Zero is "technically" not totally positive for this computation
  vprintf HMFTrace, 2: "Done with IdealCMExtensions(M, %o, %o)\n", a, aa;
  return T;
end intrinsic;




///////////////////////////////////////////////////
//                                               //
//      Embedding Numbers over Unit Index        //
//                                               //
///////////////////////////////////////////////////

intrinsic EmbeddingNumberOverUnitIndex(M::ModFrmHilDGRng, data::SeqEnum, level::RngOrdIdl,
  diamond_ideal::RngOrdIdl) -> FldRatElt
  {The unit-normalized Eichler embedding count for Integers(M)[x]/(x^2 - t*x + n),
  with data = [t, n], level and diamond ideal diamond_ideal. The order is CM;
  level and diamond_ideal are nonzero integral ideals. See also OptimalEmbeddings}
  t, n := Explode(data);
  F := BaseField(M);
  return EmbeddingNumberOverUnitIndex(F, Integers(F)!(t^2 - 4*n), level, diamond_ideal);
end intrinsic;


///////////////////////////////////////////////////
//                                               //
//         Class Number and Unit Index            //
//                                               //
///////////////////////////////////////////////////

intrinsic ClassNumberandUnitIndex(ZF::RngOrd, d::RngOrdElt, hplus::RngIntElt) -> Any
  {Returns the class number and the unit index 2[Z_K^* : Z_F^*] = #mu_K [Z_K^* : mu_K Z_F^*]}
  /* This takes as input
        - K/F = a number field defined as a degree 2 extension of a totally real field F
        - D = discriminant of a defining polynomial f(x) for K
        - ZF = ring of integers of F
        - hplus = the narrow class number of F ** Note : that this is not critical for this function, can removed or or set to optional parameter **
  */


  // Preliminaries //
  K := ext<NumberField(ZF) | Polynomial([-d,0,1]) >; // Field K/F x^2 - d
  // Magma requires absolute extensions for class number and units
  Kabs := AbsoluteField(K);


  // Roots of unity
  mu_K, mapmu_K := TorsionUnitGroup(Kabs); // roots of unity
  w := #mu_K; // size of the unity group

  // The unit index is either w or 2*w.
  unitindex := w;

  // The lines with ////////// can be removed
  /* These lines with are skipping this computation when the narrow class
  number hplus is odd — since we already have the narrow class number stored */
  if hplus mod 2 eq 0 then  //////////

    // Now we set the element B
    twopower := 2^Valuation(w,2);
    if twopower eq 2 then
      B := d;
    else
      // We now create a generator for mu_K(2) the 2-power roots of unity
      g := mu_K.1;
      // oddpartw := [p[1]^p[2] : p in Factorization(w) | p[1] ne 2];
      oddpart := Integers()!(w/twopower);
      b, mKabs := IsIsomorphic(Kabs,K);
      assert b;
      zeta_2 := mKabs(mapmu_K(oddpart*g)); // zeta_2 is now an element of a CM-extension K/F
      B := Norm(1 + zeta_2);
      // B := 2 + zeta_2 + zeta_2^(-1); // this is the norm from K to F — should be equivalent to 1 + zeta_2 + 1/zeta_2
    end if;

    // the factor 2 comes into play only when B*ZF = aa^2 and aa is principal
    issquare, aa := IsSquare(B*ZF);
    if issquare eq true then
      if IsPrincipal(aa) then // Edgar: Narrowly?
        unitindex *:= 2;
      end if;
    end if;
  end if; //////////

  // Class group
  h := ClassNumber(Kabs);

  // Discriminant
  DD := Discriminant(Integers(K)); // Discriminant

  // return
  return h, unitindex, DD;
end intrinsic;



///////////////////////////////////////////////////
//                                               //
//               Extra Trace code                //
//                                               //
///////////////////////////////////////////////////



intrinsic TraceChecker(Mk::ModFrmHilD, mm::RngOrdIdl) -> Any
  {Produces the trace of mm on the space Mk}

  // Initialize
  k := Weight(Mk);
  NN := Level(Mk);
  chi := Character(Mk)^(-1); // CHECKME: I think we want inverse here
  OK := Parent(chi)`TargetRing; // CHECKME: This is weird, but should produce coefficient ring for Hecke Character
  // As in Trace: the formula does not see the signs of chi at the real
  // places, and the space is zero when they do not match the weight.
  if not IsGamma1EisensteinWeight(Character(Mk), k) then
    return OK ! 0;
  end if;
  F := BaseField(Mk);
  ZF := Integers(F);
  C,mC := ClassGroup(F); // class group
  reps := [ mC(i) : i in C ]; // class group representatives
  MJV := HilbertCuspForms(F, NN, k);
  H := CoprimeClassGroupRepresentatives(Mk);
  Tmm := HeckeOp(Mk,mm);
  K := CoefficientRing(Tmm);

  // loop over class group reps and take Trace[ T(mm) * P(aa) ] where T(mm) is the mth hecke operator and P(aa) is the diamond operator
  tr := 0;
  if mm eq 1*ZF then
    tr := &+[ chi( H[aa] ) * (OK ! Trace( DiamondOperator(MJV,aa)) ) : aa in reps ];
  else
    for aa in reps do
      D := DiamondOperator(MJV,aa);
      L := CoefficientRing(D);
      boo, mK := IsIsomorphic(L,K);
      D := Matrix(K,D);
      tr +:= chi( H[aa] ) * (OK ! Trace(Tmm * D ));
    end for;
  end if;
  return tr / #C;

end intrinsic;





// trace recursion function
// ****  FIXME: This function has not been optimized *********
// FIXME - In trace function change the Trace 0 to output 0 in the coefficient ring of Hecke character.
intrinsic TraceRecurse(Mk::ModFrmHilD, mm::RngOrdIdl, nn::RngOrdIdl) -> Any
  {Computes the trace of T(pp)^r * T(pp)^s on the space Mk}

  // initialize
  k := Weight(Mk);
  NN := Level(Mk);
  F := BaseField(Mk);
  ZF := Integers(F);
  C := ClassGroupReps(F); // class group representatives
  H := CoprimeClassGroupRepresentatives(Mk);// comprime class group reps
  Bad := [p[1] : p in Factorization(NN)]; // Bad primes
  chi := Character(Mk)^(-1); // character
  ZK := Parent(chi)`TargetRing; // Coefficient ring for the range of the Hecke Character

  // mm = 0 or nn = 0 return 0
  if IsZero(mm) or IsZero(nn) then
    return ZK ! 0;
  end if;
  // As in Trace: the formula does not see the signs of chi at the real
  // places, and the space is zero when they do not match the weight.
  if not IsGamma1EisensteinWeight(Character(Mk), k) then
    return ZK ! 0;
  end if;

  // requirements
  require #Set(k) eq 1: "Not implemented for nonparallel weights";
  require Conductor(Character(Mk)) eq 1*ZF: "Only supports characters on the narrow class group";

  // Replacing c * aa by its class representative bb drops the diamond operator
  // at the principal ideal (c * aa) / bb, which acts by psi of it. Like the
  // trace formula, this assumes chi has conductor 1, so psi only sees signs
  // here: it is 1 in even weight and +-1 in odd weight.
  psi := AssociatedPrimitiveCharacter(Character(Mk));
  // function: convert aa to standard class group rep
  function Classrep(aa)
    return [ bb : bb in C | IsPrincipal(bb*aa^(-1)) ][1];
  end function;

  /* Write T(m) * T(n) as a sum of terms a * T(b) * D(c) indexed by tuples (a,b,c) where
    - a is scalar from the hecke recusion (from the norm of an ideal),
    - b is the ideal for the hecke operator T, and
    - c is the ideal for the diamond operator D */

  // Recursion tuples
  tuples := [ [* 1, 1*ZF, 1*ZF *] ];
  for pps in Factorization(mm * nn) do
    pp := pps[1];
    r := Valuation(nn,pp);
    s := Valuation(mm,pp);
    // flag = true    <=>   no hecke recursion
    flag := (r eq 0) or (s eq 0) or (pp in Bad) select true else false;
    newtuples := [];
    for tuple in tuples do
      a,b,c := Explode(tuple);
      N := flag select [[* a, b*pp^(r+s), c *]] else [ [*  a*Norm(pp)^(i*(Max(k)-1)), b*pp^(r+s-2*i), c*pp^i  *] : i in [0..Min(r,s)]];
      newtuples cat:= N;
    end for;
    tuples := newtuples;
  end for;

  // Sum
  ans := 0;
  for t in tuples do
    // initialize
    a,b,c := Explode(t);
    // Compute trace of T(b) * D(c) on Mk
    x := (1/#C) * &+[ chi( H[aa] ) * psi( c * aa / Classrep(c * aa) ) * TraceProduct(Mk, b, Classrep(c * aa) : precomp := true) : aa in C ];
    // x := (1/#C) * &+[ chi( H[aa] ) * TraceProduct(Mk, b, Classrep(c * aa)) : aa in C ];
    // Eisenstein correction factor
    x +:= CorrectionFactor(Mk, b) * chi( c );
    // Scale by a and add to sum
    ans +:= a * x;
  end for;

  return ans;
end intrinsic;





intrinsic HeckeOp(Mk::ModFrmHilD, mm::RngOrdIdl) -> Any
  {Produces the Hecke operator mm on the space Mk}

  // initialize
  k := Weight(Mk);
  NN := Level(Mk);
  F := BaseField(Mk);
  ZF := Integers(F);
  Factmm := Factorization(mm);
  MJV := HilbertCuspForms(F, NN, k);
  // Ben: It seems like I have to sometimes run NewformDecomposition in order to produce diamond operators
  // N := NewSubspace(MJV);
  // _ := NewformDecomposition(N);


  // corner case
  if mm eq 1*ZF then
    return DiamondOperator(MJV,1*ZF);
  end if;

  // loop
  L := [];
  for pair in Factmm do

    // initialize
    pp := pair[1];
    e := pair[2];

    // first hecke matrix
    T1 := HeckeOperator(MJV, pp);
    if e eq 1 then
      L cat:= [T1];
      continue;
    elif NN subset pp then
      L cat:= [T1^e];
      continue;
    end if;

    // recurse
    D := DiamondOperator(MJV,pp);
    T2 := T1 * T1 - Norm(pp)^(Max(k) - 1) * D;

    // loop
    t := 2;
    Tprev := T2;
    Tprev2 := T1;
    while t lt e do
      Tfut := Tprev * T1 - Norm(pp)^(Max(k) - 1) * D * Tprev2;
      // update
      Tprev2 := Tprev;
      Tprev := Tfut;
      t +:= 1;
    end while;
    L cat:= [ Tprev ];
  end for;
  ans := &*L;
  return ans;
end intrinsic;


/*
///// Trace Forms ////////////


intrinsic HeckeTraceForm(Mk::ModFrmHilD) -> ModFrmHilDElt
  {Creates the trace form in the space Mk}
  M := Parent(Mk);
  ZF := Integers(M);
  Q := Rationals();
  coeffs := AssociativeArray();
  // run trace precomputation
  PrecomputeTraceForm(M);
  for bb in NarrowClassGroupReps(M) do
    coeffs[bb] := AssociativeArray();
    for nu->nn in ShintaniRepsIdeal(M)[bb] do
      if not IsZero(nn) then
        coeffs[bb][nu] := Q ! Trace( HeckeOp(Mk,nn) );
      else
        coeffs[bb][nu] := 0;
      end if;
    end for;
  end for;
  return HMF(Mk, coeffs);
end intrinsic;


*/

//////////////////////////////////////////////////////////////////////////////////////////////////////
//////////////////////////////////////////////////////////////////////////////////////////////////////


///////////////////////////////////////////////////
//                                               //
//                    Extras                     //
//                                               //
///////////////////////////////////////////////////

/*
intrinsic NewTraceForm(Mk::ModFrmHilD) -> ModFrmHilDElt
  {Creates the trace form in the space Mk}
  M := Parent(Mk);
  ZF := Integers(M);
  Q := Rationals();
  coeffs := AssociativeArray();
  for bb in NarrowClassGroupReps(M) do
    coeffs[bb] := AssociativeArray();
    for nu->nn in ShintaniRepsIdeal(M)[bb] do
      coeffs[bb][nu] := PrecompTraceProductNew(Mk, nn, 1*ZF);
    end for;
  end for;
  return HMF(Mk, coeffs);
end intrinsic;



intrinsic NewformTrace(f::ModFrmHilDElt) -> ModFrmHilDElt
  {returns the full Galois orbit of a modular form over Q}
  fSpace := Parent(f);
  M := Parent(fSpace);
  k := Weight(fSpace);
  require Set(k) ne {2}: "Only implemented when k =/= 2";
  CF := CoefficientField(f);

  result := [];
  bbs := NarrowClassGroupReps(M);
  coeff := Coefficients(f);
  for bb in bbs do
    for nn in Keys(Coefficients(f)[bb]) do
      coeff[bb][nn] := Trace(CF!coeff[bb][nn]);
    end for;
  end for;
  return HMF(fSpace,coeff);
end intrinsic;



intrinsic ActualTraceForm(Mk::ModFrmHilD) -> ModFrmHilDElt
  {Returns that Trace form as computed by Magma}
  require Set(Weight(Mk)) ne {2}: "Not implemented when k = (2,..,2)";
  //require Norm(Level(Mk)) eq 1: "Only implemented in trivial level";
  N := NewCuspForms(Mk);
  if #N eq 0 then
    return HMFZero(Mk);
  else
    return &+[NewformTrace(i) : i in N];
  end if;
end intrinsic;


intrinsic TwoLinearDependence(List::SeqEnum[ModFrmHilDElt]) -> SeqEnum[RngIntElt]
  {finds a small non-trivial integral linear combination between components of v away from nn. If none can be found return 0.}
  M := GradedRing(List[1]);
  ZF := Integers(M);
  bbs := NarrowClassGroupReps(M);
  CoeffLists := [[] : i in [1..#List]];
  for bb in bbs do
    for nn in IdealsByNarrowClassGroup(M)[bb] do // Edgar: are you sure?
      if nn ne 0*ZF then
        for i in [1..#List] do
          Append(~CoeffLists[i], Coefficients(List[i])[bb][nn]);
        end for;
      end if;
    end for;
  end for;
  return LinearDependence(CoeffLists);
end intrinsic;

*/
