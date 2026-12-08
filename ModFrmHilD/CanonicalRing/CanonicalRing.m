/////////////////////////////////////////////////////
//////////// Canonical Embeddings Code  /////////////
/////////////////////////////////////////////////////


/////////////////  Helper Functions  //////////////////



///////////   Building the Ring  //////////////////

// Builds weighted monomial ring R.
// Input: Gens: k -> Gens[k] // generators of weight k
// Output: R = Weighted polynomial ring
intrinsic ConstructWeightedPolynomialRing(Gens::Assoc)-> RngMPol
  {Return a weighted polynomial ring with #Gens[k] generators of degree k, for k in the keys of Gens}
  sordidKeys := Sort(Setseq(Keys(Gens)));
  GenWeights := &cat[[w : j in [1..#Gens[w]]] : w in sordidKeys];
  R := PolynomialRing(Rationals(), GenWeights);
  return R;
end intrinsic;

intrinsic ConstructWeightedPolynomialRing(forms::List) -> RngMPol
{Return a weighted polynomial ring whose variables correspond to the given forms.}
    return PolynomialRing(Rationals(), [Weight(f)[1] : f in forms]);
end intrinsic;

intrinsic ConstructWeightedPolynomialRing(forms::SeqEnum) -> RngMPol
{Return a weighted polynomial ring whose variables correspond to the given forms.}
    return ConstructWeightedPolynomialRing([* f : f in forms *]);
end intrinsic;


// Builds The ideal I.
// Input: R = weighted polynomial ring
// Input: Relations = An associative array of relations index by weight
// Output: I
intrinsic ConstructIdeal(R::RngMPol, Relations::Assoc)-> RngMPol
  {Returns the ideal I determined by the relations}

  PolynomialList := [];
  for i in Keys(Relations) do
    PolynomialList cat:= RelationstoPolynomials(R, Relations[i], i);
  end for;
  return ideal<R | PolynomialList>;
end intrinsic;





///////////////   Conversion  /////////////////////

// This is a subfunction to the ConstructIdeal function
// Input: R = a graded polynomial ring with weighted generators
// Input: Relationlist = A list of relations in weight k. The relations are coefficients in terms of basis from MonomialsOfWeightedDegree(R,k).
// Input: k = the weight.
// Output: polynomials in the graded ring representing the relations
intrinsic RelationstoPolynomials(R::RngMPol, Relationlist::SeqEnum, k::RngIntElt) -> Any
  {Contructs polynomials from the relations}

  Monomials := MonomialsOfWeightedDegree(R, k);
  PolynomialList := [];
  for rel in Relationlist do
    RelationPolynomial := 0;
    for j := 1 to #rel do
      RelationPolynomial +:= Monomials[j]*rel[j];
    end for;
    Append(~PolynomialList, RelationPolynomial);
  end for;
  return PolynomialList;
end intrinsic;

// Converts the abstract monomials back into HMFS.
// Input: GenList = the list of HMFS corresponding to the variables of the polynomials
// Input: MonomialGens = the list of abstract polynomial generators
// Input: The space
// Output: The evaluated monomials, so a list of modular forms.
intrinsic EvaluateMonomials(Gens::Assoc, MonomialGens::SeqEnum[RngMPolElt]) -> SeqEnum
  {For a given set of HMF this produces all multiples with weight k}

  // this uses the same order as ConstructWeightedPolynomialRing
  sordidKeys := Sort(Setseq(Keys(Gens)));
  GenList := Sum([* SequenceToList(Gens[w]): w in sordidKeys*] : empty := [* *]);
  return EvaluateMonomials(GenList, MonomialGens);
end intrinsic;

intrinsic EvaluateMonomials(GenList::List, MonomialGens::SeqEnum[RngMPolElt]) -> SeqEnum
{For a given set of HMF this produces all multiples with weight k}

  return [Product([* GenList[k]^exp[k] : k in [1..#GenList] *]) where exp := Exponents(mon) : mon in MonomialGens];
  /*
  for j := 1 to #MonomialGens do
    Exp := Exponents(MonomialGens[j]);
    CurrMonomial := 1;
    for k := 1 to #GenList do
      if Exp[k] ne 0 then
        CurrMonomial *:= GenList[k]^Exp[k];
      end if;
    end for;
    EvalMonomials[j] := CurrMonomial;
  end for;

  return EvalMonomials;
  */
end intrinsic;

intrinsic EvaluateMonomials(GenList::SeqEnum, MonomialGens::SeqEnum[RngMPolElt]) -> Any
  {For a given set of HMF this produces all multiples with weight k}

  return EvaluateMonomials([* f : f in GenList *], MonomialGens);
end intrinsic;

intrinsic Evaluate(F::RngMPolElt, v::SeqEnum[ModFrmHilDElt]) -> ModFrmHilDElt
{Given a multivariate polynomial `F` with `n` variables, and a list `v` of Hilbert Modular
Forms, return `F(v[1], ..., v[n])`. No attempt is made to check whether this is well-defined.}
    return Evaluate(F, [* x : x in v *]);
end intrinsic;

// TODO: Someone, somewhere may override this function because List has no element type
intrinsic Evaluate(F::RngMPolElt, v::List) -> ModFrmHilDElt
{Given a multivariate polynomial `F` with `n` variables, and a list `v`, return
`F(v[1], ..., v[n])`. No attempt is made to check whether this is well-defined.}
    coeffs, mons := CoefficientsAndMonomials(F);
    eviled_mons := EvaluateMonomials(v, mons);
    return &+[coeffs[i] * eviled_mons[i] : i in [1..#eviled_mons]];
end intrinsic;


////////// Computing new relations in weight k ///////////////////

// Returns monomials generating the weight k space inside R/I
// Input: MonomialsinR = MonomialsOfWeightedDegree(R,k) for the ring R
// Input: Quo = R/I The polynomial ring with weighted generators
// Input: k weight for monomials
// Output: MonomialGens = List of monomials generating the weight k space inside R/I
intrinsic MonomialGenerators(R::RngMPol, Relations::Assoc, k::RngIntElt) -> SeqEnum
  {Returns generators for the weight k monomials in R/I}
      Ideal := ConstructIdeal(R, Relations);
      return MonomialGenerators(R, Ideal, k);
end intrinsic;


intrinsic MonomialGenerators(R::RngMPol, I::RngMPol, degrees::SeqEnum[RngIntElt]) -> SeqEnum
{}
    leadmonoms := [LeadingMonomial(f) : f in GroebnerBasis(I)];
    result := [];

    for k in degrees do
        monoms := MonomialsOfWeightedDegree(R,k);
        result cat:= [f : f in monoms | &and[not IsDivisibleBy(f, m) : m in leadmonoms]];
    end for;

    return result;
end intrinsic;

intrinsic MonomialGenerators(R::RngMPol, I::RngMPol, k::RngIntElt) -> SeqEnum
{}
    return MonomialGenerators(R, I, [k]);
end intrinsic;

intrinsic MonomialGenerators(I::RngMPol, k::RngIntElt) -> SeqEnum
{}
    return MonomialGenerators(Generic(I), I, [k]);
end intrinsic;

//////////////////////////////////////////////////////////////////////
//
// Main functions
//
//////////////////////////////////////////////////////////////////////


function jacobian_index_tuples(weights, count, total, first)
  if count eq 0 then
    return total eq 0 select [[]] else [];
  end if;
  tuples := [];
  for i := first to #weights - count + 1 do
    if weights[i] gt 0 and weights[i] le total then
      for rest in $$(weights, count - 1, total - weights[i], i + 1) do
        Append(~tuples, [i] cat rest);
      end for;
    end if;
  end for;
  return tuples;
end function;

procedure weighted_jacobian_candidate(gens, indices, Mk, ~expansions, ~candidate)
  candidate := false;
  M := Parent(Mk);
  n := Degree(BaseField(M));
  bbs := NarrowClassGroupReps(M);
  inputs := [*gens[i] : i in indices*];
  for f in inputs do
    if GradedRing(f) ne M or Level(f) ne Level(Mk)
        or #Weight(f) ne n or Weight(f)[1] le 0
        or not &and[w eq Weight(f)[1] : w in Weight(f)]
        or Keys(Components(f)) ne SequenceToSet(bbs)
        or (not ISA(Type(CoefficientRing(f)), FldNum)
            and Type(CoefficientRing(f)) ne FldRat) then
      return;
    end if;
  end for;
  productParent := &*[M | Parent(f) : f in inputs];
  MJ := HMFSpace(M, Level(Mk), Weight(Mk), Character(productParent)
      : unitcharacters := UnitCharacters(productParent));
  if MJ ne Mk then
    return;
  end if;

  try
    K := Rationals();
    for f in inputs do
      if CoefficientRing(f) ne K then
        K := SafeCompositum(K, CoefficientRing(f));
      end if;
    end for;
    prec := Min([Precision(f) : f in inputs]);
    components := AssociativeArray();
    for bb in bbs do
      ps := [];
      for i in indices do
        key := <i, bb>;
        if not IsDefined(expansions, key) or expansions[key][1] ne K then
          f := gens[i];
          if CoefficientRing(f) ne K then
            f := ChangeCoefficientRing(f, K);
          end if;
          expansions[key] := <K, LowerSetExpansion(Components(f)[bb])>;
        end if;
        p := expansions[key][2];
        if Type(Parent(p)) ne RngMPol or Rank(Parent(p)) ne n then
          return;
        end if;
        Append(~ps, p);
      end for;
      Rq := Parent(ps[1]);
      ps := [Rq!p : p in ps];
      rows := [Weight(inputs[i])[1]*ps[i] : i in [1..n + 1]]
          cat &cat[[Rq.j*Derivative(ps[i], j) : i in [1..n + 1]] : j in [1..n]];
      det := Determinant(Matrix(Rq, n + 1, n + 1, rows));
      // Zero-extending partial determinants need not preserve the product character.
      components[bb] := HMFComponent(MJ, bb, det, prec : LowerSet := true);
    end for;
    candidate := HMFSumComponents(MJ, components);
    vprintf HilbertModularForms, 2 : "Jacobian computed at weight %o on %o components\n",
        Weight(Mk)[1], #bbs;
  catch e
    vprintf HilbertModularForms, 2 : "Jacobian declined: unsupported expansions (%o)\n", e;
    candidate := false;
  end try;
end procedure;

intrinsic ConstructGeneratorsAndRelations(
  M::ModFrmHilDGRng,
  N::RngOrdIdl,
  MaxWeightGens::RngIntElt,
  MaxWeightRelations::RngIntElt
  :
  LowestWeight := 2,
  Alg := "Standard",
  IdealClassesSupport := false,
  Symmetric := false,
  JacobianGenerator := false,
  ComputeNewGenerators := true,
  NumberOfTraceForms := 0,
  PrecomputedGens := AssociativeArray()
  ) -> Tup
{Generator, relation and monomial associative arrays for level N in M, indexed
by parallel weight.
MaxWeightGens and MaxWeightRelations bound generator and relation weights.
LowestWeight (default 2) is the initial generator weight and must be 2.
Alg (default "Standard") selects the ComplementBasis algorithm.
IdealClassesSupport (default false) restricts generators to the listed components;
false includes all narrow ideal classes.
Symmetric (default false) requires invariance under base-field automorphisms.
JacobianGenerator (default false) enables positive parallel-weight Jacobians
when the ordinary class number is one and Symmetric is false.
ComputeNewGenerators (default true) searches for missing generators.
NumberOfTraceForms (default 0) is the number of trace forms used in basis completion.
PrecomputedGens (default AssociativeArray()) supplies complete generator lists indexed by weight.
See also ApproximateGradedRing}

  if IdealClassesSupport cmpeq false then
    IdealClassesSupport := NarrowClassGroupReps(M); // the default is all ideals classes
  end if;

  require Type(PrecomputedGens) eq Assoc: "The parameter 'PrecomputedGens' must be an associative array";
  Gens := AssociativeArray();
  Relations := AssociativeArray();
  Monomials := AssociativeArray();
  n := Degree(BaseField(M));
  CoeffCount := NumberOfCoefficients(M);

  have_dim_formula := IdealClassesSupport eq NarrowClassGroupReps(M) and not Symmetric;
  tryJacobian := JacobianGenerator and not Symmetric;
  if tryJacobian and ClassNumber(BaseField(M)) ne 1 then
    vprint HilbertModularForms : "Jacobian declined: ordinary class number is not one";
    tryJacobian := false;
  end if;
  jacobianExpansions := AssociativeArray();
  KnownRelations := false;

  // Computing Trace forms 
  F := BaseField(M);
  bound := 500;
  I := IdealsUpTo(bound, F);
  while #I lt NumberOfTraceForms do
    bound *:= 2;
    I := IdealsUpTo(bound, F);
  end while;
  // Ideals
  TraceFormIdeals := (NumberOfTraceForms eq 0) select [] else I[1..NumberOfTraceForms];
  PrecomputeTraceForms(M, TraceFormIdeals);

  /////////////////////
  // Generators of lowest weight.

  ASSUME_PARALLEL_WEIGHT := true; // This may change in the future.
  keys := Keys(PrecomputedGens);

  assert ASSUME_PARALLEL_WEIGHT;
  minimalGenWeight := 2;

  if IsDefined(PrecomputedGens, minimalGenWeight) then
      basis := PrecomputedGens[minimalGenWeight];

  elif ComputeNewGenerators then
      basis := Basis(HMFSpace(M, N, [minimalGenWeight : i in [1..n]]) : IdealClassesSupport := IdealClassesSupport, Symmetric:=Symmetric);
      assert not IsNull(basis);
  else
      msg := "No generators of parallel weight 2 found. Functionality for non-parallel weight "*
             "is currently missing. If you did use the function for the parallel weight case, "*
             "some other error has occured. Finally, if you want to compute Syzygies between "*
             "the given set of Precomputed Generators, use the function `Syzygies`.";
      error msg;
  end if;

  Gens[minimalGenWeight] := basis;
  vprintf HilbertModularForms : "Weight: %o     Generators: %o Relations: %o\n", LowestWeight, #Gens[LowestWeight],  0;

  // NOTE: Kept in case the code below inspires what to do in non-parallel weight.
  //
  /* LowestWeightBasis := []; // IsNull = True */
  /* for k := LowestWeight to MaxWeightGens by 2 do */
  /*   if IsDefined(PrecomputedGens, k) then */
  /*     Gens[k] := PrecomputedGens[k]; */
  /*     assert not IsNull(Gens[k]); */
  /*     break; */

  /*   elif ComputeNewGenerators then // Can't this be improved using the dimension formula, when available? */
  /*     Mk := HMFSpace(M, N, [k : i in [1..n]]); */
  /*     Bk := Basis(Mk : IdealClassesSupport:=IdealClassesSupport, Symmetric:=Symmetric); */

  /*     if not IsNull(Bk) then */
  /*         Gens[k] := Bk; */
  /*         break; */
  /*     end if;        */
  /*   end if; */
  /* end for; */

  /* if #Gens eq 0 then */
  /*   return <Gens, Relations, Monomials>; */
  /* end if; */

  for k := minimalGenWeight + 2 to MaxWeightRelations by 2 do
    vprintf HilbertModularForms : "Weight: %o, Gens = %o\n", k, [<elt, #Gens[elt]> : elt in Keys(Gens)];
    Mk := HMFSpace(M, N, [k : i in [1..n]]);

    if have_dim_formula then
      // Before we evaluate monomials, make sure precision is high enough
      // NOTE: we don't have dimensions per component
      require CoeffCount ge Dimension(Mk): "Precision is too low in comparison to the dimension of the space";
    end if;


    ///////////////////////////////////
    // Finding relations among the old generators in the current degree.

    sordidKeys := Sort(Setseq(Keys(Gens)));
    gens := Sum([* SequenceToList(Gens[k]): k in sordidKeys *] : empty := [* *]);

    KnownRelations, weightedSymBasis := SyzygiesAndKBase(gens, k : KnownRelations:=KnownRelations, IdealClassesSupport:=IdealClassesSupport);
    weightedSymBasis := [x : x in weightedSymBasis]; // Convert to SeqEnum
    fromLowerWeightDim := #weightedSymBasis;

    // Assign relations to the dictionary.
    weight_k_relations := [r : r in Basis(KnownRelations) | Degree(r) eq k];

    if not IsNull(weight_k_relations) then
      MonomialsinR := MonomialsOfWeightedDegree(Generic(KnownRelations), k);
      Relations[k] := [[MonomialCoefficient(rel, m) : m in MonomialsinR] : rel in weight_k_relations];
      Monomials[k] := MonomialGenerators(KnownRelations, k);
    end if;


    ///////////////////////////////////
    // Sanity check.

    if IsDefined(PrecomputedGens, k) then
        //if not IsNull(Gens[k]) then // Gens[k] is never assigned before this, so this condition looks pointless.
        Gens[k] := PrecomputedGens[k];
        shouldBeZero := #LinearDependence(Gens[k] cat weightedSymBasis : IdealClasses:=IdealClassesSupport);
        require shouldBeZero eq 0: Sprintf("A subset of PrecomputedGens[%o] can be generated by lower order terms", k);
        //end if;
    end if;

    ///////////////////////////////////
    // Adding new generators.

    if k le MaxWeightGens and not IsDefined(PrecomputedGens, k) and ComputeNewGenerators then

      knownDim := have_dim_formula select Dimension(Mk) else false;

      augmentedBasis := weightedSymBasis;
      if tryJacobian and (knownDim cmpeq false or #augmentedBasis lt knownDim) then
        weights := [Weight(f)[1] : f in gens];
        for indices in jacobian_index_tuples(weights, n + 1, k - 2, 1) do
          weighted_jacobian_candidate(gens, indices, Mk, ~jacobianExpansions, ~candidate);
          if candidate cmpeq false then
            continue;
          end if;
          prec := Min([Precision(f) : f in augmentedBasis cat [candidate]]);
          r := #augmentedBasis eq 0 select 0 else
              Rank(CoefficientsMatrix(augmentedBasis
                  : IdealClasses := IdealClassesSupport, prec := prec));
          if r ne #augmentedBasis then
            continue;
          end if;
          if Rank(CoefficientsMatrix(augmentedBasis cat [candidate]
              : IdealClasses := IdealClassesSupport, prec := prec)) eq r + 1 then
            if #augmentedBasis eq 0 then
              augmentedBasis := Basis([candidate]);
            else
              // ComplementBasis needs a common coefficient field and precision on both sides.
              commonForms := ChangeToCompositumOfCoefficientFields(augmentedBasis cat [candidate]);
              commonPrefix := [f + 0*commonForms[#commonForms] : f in commonForms[1..r]];
              augmentedBasis cat:= ComplementBasis(commonPrefix, Basis(commonForms) : Alg := Alg);
            end if;
            vprintf HilbertModularForms :
                "Jacobian accepted at weight %o on %o components (rank %o -> %o)\n",
                k, #Keys(Components(candidate)), r, r + 1;
            if knownDim cmpne false and #augmentedBasis eq knownDim then
              break;
            end if;
          end if;
        end for;
      end if;
      basisWeightk := ExtendBasis(augmentedBasis, Mk :
                                  Alg := Alg,
                                  KnownMkDimension := knownDim,
                                  IdealClassesSupport := IdealClassesSupport,
                                  TraceFormIdeals := TraceFormIdeals,
                                  Symmetric := Symmetric);

      newGens := basisWeightk[fromLowerWeightDim + 1 .. #basisWeightk];

      // Update the generators of degree k based on the computed weight k forms.
      if #newGens gt 0 then
          Gens[k] := newGens;
      end if;

      vprintf HilbertModularForms : "Weight: %o Dim: %o, fromLowerWeightDim: %o\n", k,  knownDim, fromLowerWeightDim;
    end if;

    ///////////////////////////////////
    // VPRINT INFO.
    newgens := IsDefined(Gens, k) select #Gens[k] else 0;

    // TODO: we don't have dimensions per component
    dim := have_dim_formula select Dimension(Mk) else "??";
    weight_str := Sprintf((k gt MaxWeightGens) select "Weight: %o > MaxWeightGens" else "Weight: %o", k);
    vprintf HilbertModularForms : "%o, Dimension: %o, fromLowerWeightDim: %o, New generators: %o \n", weight_str, dim, fromLowerWeightDim, newgens;
  end for;

  return <Gens, Relations, Monomials>;
end intrinsic;


intrinsic ExtendBasis(forms::SeqEnum[ModFrmHilDElt], Mk :
                      Alg                 := "Standard",
                      KnownMkDimension    := false,
                      IdealClassesSupport := false,
                      TraceFormIdeals := [],
                      Symmetric     := false) -> SeqEnum
{Given a sequence Q of r linearly independent elements of a space M and a subspace V of M
containing the elements of Q, extend the elements of Q to a basis for U; the basis is
returned in the form of a sequence T such that T[i] = Q[i] for i in [ 1 .. r ].
It is assumed that `forms` are linearly independent.}

    if KnownMkDimension cmpne false and KnownMkDimension eq #forms then
        return forms;

    vprint HilbertModularForms : "Looking for generators in Eisenstein / Traceforms";
    elif KnownMkDimension cmpne false and KnownMkDimension ne #forms then
        // First try our luck with just Eisenstein series. If that fails, use the fallback.

        eisensteinbasis := EisensteinBasis(Mk : IdealClassesSupport:=IdealClassesSupport, Symmetric:=Symmetric);
        traceforms := [ TraceForm(Mk,aa) : aa in TraceFormIdeals ];
        try
            moreforms_input := forms cat eisensteinbasis;
            if #traceforms ne 0 then
                moreforms_input cat:= traceforms;
            end if;
            moreforms := Basis(moreforms_input);
            coeffs_matrix := CoefficientsMatrix(moreforms : IdealClasses:=IdealClassesSupport);

            // TODO: This double complement call can surely be optimized away.
            if Rank(coeffs_matrix) eq KnownMkDimension then
                return forms cat ComplementBasis(forms, Basis(moreforms) : Alg := Alg);
            end if;
        catch e
            vprint HilbertModularForms : "Eisenstein / Traceforms shortcut failed; opening full basis";
        end try;
    end if;

    vprint HilbertModularForms : "Opening Basis! This may be slow";
    // Apply the fallback strategy.
    Basisweightk := Basis(Mk : IdealClassesSupport:=IdealClassesSupport, Symmetric:=Symmetric);
    return forms cat ComplementBasis(forms, Basisweightk: Alg := Alg);
end intrinsic;


/////////////////////////////////////////////////////////////////////////////////////
//
// Syzygies (Anticipated Interface)
//
/////////////////////////////////////////////////////////////////////////////////////

MAX_RELATION_DEGREE_DEFAULT := -999;

intrinsic Syzygies(forms : MaxRelationDegree := MAX_RELATION_DEGREE_DEFAULT) -> RngMPol
{Return the ideal of Syzygies of the given list of Hilbert Modular Forms. The Syzygies returned as an ideal generated by
the syzygies up to the degree specified by the parameter 'MaxRelationWeight'. }

    MSG := ("Please set the 'MaxRelationDegree' parameter. "
	    * "At this time we cannot determine a "
	    * "suitible bound based on theory/precision by default.");

    require MaxRelationDegree ne -999 : MSG;
    return Syzygies(forms, [2..MaxRelationDegree by 2]);
end intrinsic;

/////////////////////////////////////////////////////////////////////////////////////
//
// Syzygies.
//
/////////////////////////////////////////////////////////////////////////////////////

// Might be better to rename this "SyzygiesOfDegree"
intrinsic Syzygies(forms, degree::RngIntElt : KnownRelations:=false) -> RngMPol
{}
    return Syzygies(forms, [degree] : KnownRelations:=KnownRelations);
end intrinsic;

// TODO: Should degree refer to the weight of the Syzygy? The implementation is certainly more complicated.
// It also totally screws up the use-case within ConstructGeneratorsAndRelations Probably should be a parameter.
//
intrinsic Syzygies(forms, degrees::SeqEnum[RngIntElt] :
                   KnownRelations := false,
                   IdealClassesSupport := false) -> RngMPol
{Return the ideal of Syzygies of the given list of Hilbert Modular Forms. The Syzygies returned as an ideal generated by
the syzygies in the degrees specified by the second input. In this case, the degree of a Syzygy refers to its weighted degree as
a polynomial in the provided forms.
Only Parallel weight is supported.}

    require #forms gt 0: "Number of forms must be non-zero.";
    Mothership := Parent(Parent(forms[1]));
    R := ConstructWeightedPolynomialRing(forms);

    // The parent of the ring containing the KnownRelations is assumed to identify with the
    // given forms via the  morphism `UPar -> k[f1, f2, ..., fn]` given by `R.i -> fi`,
    // and the remaining variables are projected away. If the relations contain any of these tail
    // variables, then an error is raised.

    if KnownRelations cmpeq false then
        I := ideal<R|>;
    else
        require Type(KnownRelations) eq RngMPol : "Known relations must be encoded as an ideal.";

        UPar := Generic(KnownRelations);
        inclusionRank := Min(Rank(R), Rank(UPar));

        tailvars := [UPar!0 : i in [1..inclusionRank]] cat [UPar.i : i in [Rank(R) + 1 .. Rank(UPar)]];
        require &and[Degree(Evaluate(rel, tailvars)) le 0 : rel in Basis(KnownRelations)] : "Uncoercible variable in relations.";

        main_part := [R.i : i in [1..inclusionRank]];
        zero_part := [0 : i in [1..Rank(UPar)-Rank(R)]];

        map_eqns :=  main_part cat zero_part;
        mp := hom<UPar->R | map_eqns>;
        I := ideal<R | [mp(f) : f in Basis(KnownRelations)]>;
    end if;

    for k in degrees do

        MonomialsGens := MonomialGenerators(R, I, k);
        EvaluatedMonomials := EvaluateMonomials(forms, MonomialsGens);
        RelationCoeffs := LinearDependence(EvaluatedMonomials : IdealClasses:=IdealClassesSupport);

        for rel in RelationCoeffs do
            p := Polynomial(rel, MonomialsGens);
            I +:= ideal<R|p>;
        end for;
    end for;

    return I;
end intrinsic;


intrinsic SyzygiesAndKBase(forms, degree::RngIntElt :
                   KnownRelations := false,
                   IdealClassesSupport := false) -> RngMPol
{}
    return SyzygiesAndKBase(forms, [degree] : KnownRelations:=KnownRelations, IdealClassesSupport:=IdealClassesSupport);
end intrinsic;

intrinsic SyzygiesAndKBase(forms, degrees::SeqEnum[RngIntElt] :
                   KnownRelations := false,
                   IdealClassesSupport := false) -> RngMPol
{Return the ideal of Syzygies of the given list of Hilbert Modular Forms as well as a basis of
modular forms for the k-vector space  `SUM_(d in degrees) k[f1, ..., fn]_d/Relations` . The degree
refers to the weight of the relation. Only Parallel weight is supported.}

    syz := Syzygies(forms, degrees : KnownRelations:=KnownRelations, IdealClassesSupport:=IdealClassesSupport);
    R := Generic(syz);

    kbase := [* *];
    for k in degrees do
        kbaseMonomials := MonomialGenerators(R, syz, k);
        kbase := kbase cat SequenceToList(EvaluateMonomials(forms, kbaseMonomials));
    end for;

    return syz, kbase;
end intrinsic;


intrinsic SymmetricPower(Mk::ModFrmHilD, m::RngIntElt :
                         KnownRelations := false,
                         IdealClassesSupport := false) -> SeqEnum
{Given a space of Hilbert modular forms (of weight `k`), compute a basis for the `m`-th
symmetric power within the space of Hilbert Modular Forms of weight `km`. }
    k := Weight(Mk)[1];
    assert k eq Weight(Mk)[2];

    return SymmetricPower(Basis(Mk), m :
                          KnownRelations:=KnownRelations,
                          IdealClassesSupport := IdealClassesSupport);
end intrinsic;

intrinsic SymmetricPower(forms::SeqEnum, m::RngIntElt:
                         KnownRelations := false,
                         IdealClassesSupport := false) -> SeqEnum
{Given a sequence of Hilbert modular forms of weight `k`, compute a basis for the `m`-th
symmetric power of the space spanned by these forms.}
    if #forms eq 0 then
        return [];
    end if;

    // TODO: Right now only parallel weight is supported.
    k := Weight(forms[1])[1];
    assert k eq Weight(forms[1])[2];
    return [f : f in WeightedSymmetricPower(forms, m*k :
                                            KnownRelations := KnownRelations,
                                            IdealClassesSupport := IdealClassesSupport)];
end intrinsic;


intrinsic WeightedSymmetricPower(forms, k:
                                 KnownRelations := false,
                                 IdealClassesSupport := false) -> SeqEnum
{Given a list of Hilbert Modular forms, compute the forms of weight `k` obtained by polynomial
combinations of the given ones.}

    _, kbase := SyzygiesAndKBase(forms, k : KnownRelations:=KnownRelations, IdealClassesSupport:=IdealClassesSupport);
    return kbase;
end intrinsic;


/////////////////////////////////////////////////////////////////////////////////////
//
// Auxilliary functions
//
/////////////////////////////////////////////////////////////////////////////////////

intrinsic QuadSpace(D::RngIntElt, prec::RngIntElt)-> Any
  {Easy way to produces a quadratic space with Discriminant D and precision prec}

  K := QuadraticField(D);
  OK := Integers(K);
  M := GradedRingOfHMFs(K, prec);
  return M,1*OK;
end intrinsic;

intrinsic MakeScheme(Gens::Assoc, Relations::Assoc)-> Any
  {Returns the Scheme}
  R := ConstructWeightedPolynomialRing(Gens);
  PolynomialList := [];
  for i in Keys(Relations) do
    rels := RelationstoPolynomials(R,Relations[i],i);
    // Adding verification that the relations are satisfied
    // This is in order to verify we did not mess up the ordering.
    for rel in rels do
      coeffs, mons := CoefficientsAndMonomials(rel);
      // A zero relation polynomial gives empty coeffs/mons, for which &+[] is
      // illegal; such a relation is trivially satisfied, so skip the check.
      if #coeffs gt 0 then
        evaluated_mons := EvaluateMonomials(Gens, mons);
        assert &+[coeffs[i]*evaluated_mons[i] : i in [1..#coeffs]] eq 0;
      end if;
    end for;
    PolynomialList cat:= rels;
  end for;

  P := ProjectiveSpace(R);
  S := Scheme(P, PolynomialList);
  return S;
end intrinsic;

intrinsic VerifyRelationsVanishOnGenerators(Gens::Assoc, Relations::Assoc)
  {Assert that every relation in Relations, interpreted as a polynomial in the weighted
   ring built from Gens, vanishes identically when evaluated on the actual generator
   q-expansions. This catches variable-ordering corruption that the Hilbert-series check
   (which only sees the relation degrees) cannot detect: a scrambled relation of the same
   degree passes the series check but fails to vanish on the forms.}

  R := ConstructWeightedPolynomialRing(Gens);
  // Generator forms in the SAME sorted-weight order used to build R.
  gl := Sum([* SequenceToList(Gens[w]) : w in Sort(Setseq(Keys(Gens))) *] : empty := [* *]);
  for i in Keys(Relations) do
    for rel in RelationstoPolynomials(R, Relations[i], i) do
      assert IsZero(Evaluate(rel, gl));
    end for;
  end for;
end intrinsic;

intrinsic MakeHilbertSeries(Gens::Assoc, Relations::Assoc, n::RngIntElt)-> Any
  {Returns Hilbert series with precision n}

  R := ConstructWeightedPolynomialRing(Gens);

  PolynomialList := [];
  for i in Keys(Relations) do
    PolynomialList cat:= RelationstoPolynomials(R,Relations[i],i);
  end for;

  I := ideal<R | PolynomialList>;

  N := HilbertNumerator(I);
  D := HilbertDenominator(I);
  H := HilbertSeries(I, n);

  //return N,D
  return H;
end intrinsic;

intrinsic HilbertSeriesOfPresentation(Gens::Assoc, Relations::Assoc) -> FldFunRatUElt
  {Return the Hilbert series of the presentation Q[Gens]/Relations as a rational function.}
  R := ConstructWeightedPolynomialRing(Gens);
  PolynomialList := [];
  for i in Keys(Relations) do
    PolynomialList cat:= RelationstoPolynomials(R, Relations[i], i);
  end for;
  I := ideal<R | PolynomialList>;
  return HilbertSeries(I);
end intrinsic;

intrinsic CanonicalBasis(Gens::Assoc, Relations::Assoc, f::ModFrmHilDElt) -> Any
{return a basis for the space of modular forms in weight n, in terms of
        monomials of the "canonical" generators}

  Weight := Weight(f);
  R := ConstructWeightedPolynomialRing(Gens);
  MonomialsinR := MonomialsOfWeightedDegree(R,Weight[1]);
  MonomialsGens := MonomialGenerators(R,Relations,Weight[1]);
  EvaluatedMonomials := EvaluateMonomials(Gens, MonomialsGens);

  relations := LinearDependence(EvaluatedMonomials);
  while relations ne [] do
    r := relations[1];
  i := 1;
    while r[i] eq 0 do
      i := i + 1;
    end while;
    Remove(~EvaluatedMonomials,i);
  end while;

  return EvaluatedMonomials, MonomialsGens;
end intrinsic;

intrinsic GeneratorsAndRelations(F::FldNum, N::RngOrdIdl: Precision:=20, MaxRelationWeight:=20, MaxGeneratorWeight:=2, LowestWeight := 2, Alg := "Standard") -> Any
{returns relations up to weight MaxRelationWeight in generators up to MaxGeneratorWeight; only for parallel weight}
  GrRing := GradedRingOfHMFs(F, Precision);
  gens, rels, mons := ConstructGeneratorsAndRelations(GrRing, N, MaxGeneratorWeight, MaxRelationWeight
                                             : LowestWeight := LowestWeight,
                                               Alg := Alg);
  return gens, rels, mons;
end intrinsic;


function testGeneratorsAndRelations(F, N, Precision,
                                    MaxRelationWeight,
                                    MaxGeneratorWeight :
                                    HilbSerPrec:=20,
                                    Alg:="Standard")
  M := GradedRingOfHMFs(F,Precision);
  g, r, m := GeneratorsAndRelations(F, N : Precision := Precision,
                                    MaxRelationWeight:=MaxRelationWeight,
                                    MaxGeneratorWeight:=MaxGeneratorWeight, Alg := Alg);
  hilb := MakeHilbertSeries(g,r,HilbSerPrec);
  max_k := HilbSerPrec-2;
  ZF := Integers(F);
  dim4 := Dimension(HMFSpace(M, N, [4,4]));
  dim_eis := dim4 - Trace(HMFSpace(M, N, [4,4]), 1*ZF);
  for half_k in [2..max_k div 2] do
    k := 2*half_k;
    trace := Trace(HMFSpace(M,N,[k,k]), 1*ZF);
    if (trace + dim_eis ne Coefficient(hilb,k)) then
      vprintf HilbertModularForms : "missing generators in degree %o\n", k;
      return false, k;
    end if;
  end for;
  return true;
end function;

function polyComplexity(g,r)
    X := MakeScheme(g,r);
    polys := DefiningPolynomials(X);
    vecs := [* Vector(Coefficients(p)) : p in polys *];
    // TODO : Replace by height (max (num, denom))
    return &+[(v,v) : v in vecs];
end function;

/////////////////////////////////////////////////////
//
// Construction of schemes
//
/////////////////////////////////////////////////////

// Given a number field F, a level NN, and a bound B on the weight of the generators, return the precision (number of coefficients) required to do linear algebra
intrinsic ComputePrecisionFromHilbertSeries(NN::RngOrdIdl, B::RngIntElt) -> RngIntElt
  {Compute the number of q-expansion coefficients needed from the coefficients of the Hilbert series}
  F := NumberField(Order(NN));
  H := HilbertSeries(F,NN);
  Pow<T> := PowerSeriesRing(Rationals(), B+1);
  return 10*Integers()!Coefficient(Pow!H, B) + 10;
end intrinsic;

intrinsic HilbertModularImage(forms::List, maxRelationDegree::RngIntElt) -> Sch
{Given a list (of type List) of Hilbert modular forms, compute the Zariski closure of the image of the rational map
defined by these forms into a weighted projective space (with weights the weight of the forms).
The second argument determines the maximum degree in which Syzygies are searched for.}

    syz := Syzygies(forms : MaxRelationDegree := maxRelationDegree);
    R   := Generic(syz);
    Amb := Proj(R);
    return Scheme(Amb, syz);
end intrinsic;

/////////////////////////////////////////////////////
//
//    Algebraic independence and HilbertModularVariety algorithm
//
/////////////////////////////////////////////////////

intrinsic AlgebraicallyIndependent(forms::SeqEnum[ModFrmHilDElt]
    : IdealClassesSupport := false) -> BoolElt
{Check if the given forms are algebraically independent using the Jacobian criterion.
The forms should all have the same parallel weight, and there should be n+1 of them where
n = [F:Q]. Returns true if algebraic independence is certified on at least one component.
Exponents outside that component's Fourier lattice have known zero coefficients.}

  n := Degree(BaseField(GradedRing(forms[1])));
  require #forms eq n + 1 : "Expected n+1 forms where n = degree of the base field";

  M := GradedRing(forms[1]);
  if IdealClassesSupport cmpeq false then
    IdealClassesSupport := NarrowClassGroupReps(M);
  end if;

  for bb in IdealClassesSupport do
    // Find a pivot form with nonzero constant term on this component
    pivot := 0;
    for i in [1..#forms] do
      f_bb := Components(forms[i])[bb];
      exp := Expansion(f_bb);
      R_exp := Parent(exp);
      ct := MonomialCoefficient(exp, R_exp!1);
      if ct ne 0 then
        pivot := i;
        break;
      end if;
    end for;

    if pivot eq 0 then
      vprintf HilbertModularForms : "AlgebraicallyIndependent: no pivot with nonzero constant term on component %o\n", bb;
      continue;
    end if;

    // Compute ratios g_i = f_i / f_pivot for i != pivot
    f0_bb := Components(forms[pivot])[bb];
    ratio_comps := [];
    for i in [1..#forms] do
      if i ne pivot then
        fi_bb := Components(forms[i])[bb];
        gi_bb := fi_bb / f0_bb;
        require IsMultivariate(gi_bb) :
          "The Jacobian certificate requires the multivariate expansion representation";
        Append(~ratio_comps, gi_bb);
      end if;
    end for;
    prec_bb := Min([Precision(g) : g in ratio_comps]);
    ratios := [LowerSetExpansion(g) : g in ratio_comps];

    // An unknown ratio coefficient at d can affect det(J) at e >= d - u_j.
    // Only totally positive exponents in the Fourier lattice beyond the stored
    // lower set are unknown; coefficients outside that lattice are zero.
    // A surviving nonzero determinant coefficient certifies independence.
    stored := {};
    for p in [q : q in M`PrecisionsByComponent[bb] | q le prec_bb] do
      for nu -> _ in M`FunDomainRepsOfPrec[bb][p] do
        for _ -> e in M`LowerSet[bb][nu] do
          Include(~stored, e);
        end for;
      end for;
    end for;

    F_base := BaseField(M);
    E2N := ExpToNuMatrices(M)[bb];
    fourier_lattice := NarrowClassGroupRepsToIdealDual(M)[bb];
    // Precompute the real embeddings of the exponent-to-nu map (F is totally real),
    // so total positivity of nu(d) is a sign check on the vector d * EMBED, with an
    // exact fallback for borderline entries.
    RR := RealField(30);
    EMBED := [[RR ! Real(c) : c in Conjugates(F_base ! Eltseq(E2N[k]))] : k in [1..n]];
    tol := RR ! (10^-10);
    is_totpos := function(dd)
      borderline := false;
      for l in [1..n] do
        s := &+[dd[k] * EMBED[k][l] : k in [1..n]];
        if s lt -tol then
          return false;
        elif s le tol then
          borderline := true;
        end if;
      end for;
      if borderline then
        return IsTotallyPositive(F_base ! Eltseq(Vector(Rationals(), dd) * E2N));
      end if;
      return true;
    end function;

    R_exp := Parent(ratios[1]);
    J := Matrix(n, n, [Derivative(ratios[i], j) : i in [1..n], j in [1..n]]);
    detJ := Determinant(J);
    det := R_exp ! 0;
    detmons := Monomials(detJ);

    if #detmons ne 0 then
      // Every input to an examined coefficient lies in this bounding box plus
      // one derivative step. Unknown inputs forbid coefficients e >= d - u_j.
      Bmax := [Max([Exponents(m)[k] : m in detmons]) + 1 : k in [1..n]];
      thresh := {};
      for d in CartesianProduct([{0..Bmax[k]} : k in [1..n]]) do
        dd := [di : di in d];
        if dd in stored then
          continue;
        end if;
        nu := F_base ! Eltseq(Vector(Rationals(), dd) * E2N);
        if nu notin fourier_lattice then
          continue;
        end if;
        if is_totpos(dd) then
          for j in [1..n] do
            if dd[j] ge 1 then
              t := dd; t[j] -:= 1;
              Include(~thresh, t);
            end if;
          end for;
        end if;
      end for;
      thresh_sorted := Sort([t : t in thresh], func<a, b | (&+a) - (&+b)>);
      thresh_min := [];
      for t in thresh_sorted do
        dominated := false;
        for s in thresh_min do
          ok := true;
          for k in [1..n] do
            if s[k] gt t[k] then ok := false; break; end if;
          end for;
          if ok then dominated := true; break; end if;
        end for;
        if not dominated then Append(~thresh_min, t); end if;
      end for;

      // det(J)'s coefficient at e is exact iff e dominates no threshold; a
      // surviving nonzero one certifies independence, a provably dependent input
      // (det(J) identically zero) leaves none, and insufficient precision yields a
      // conservative false.
      for mon in detmons do
        e := Exponents(mon);
        dominated := false;
        for t in thresh_min do
          ok := true;
          for k in [1..n] do
            if t[k] gt e[k] then ok := false; break; end if;
          end for;
          if ok then dominated := true; break; end if;
        end for;
        if not dominated then
          det := MonomialCoefficient(detJ, mon) * mon;
          break;
        end if;
      end for;
    end if;

    if det ne 0 then
      vprintf HilbertModularForms : "AlgebraicallyIndependent: certified on component %o\n", bb;
      return true;
    end if;
  end for;

  return false;
end intrinsic;


intrinsic CandidateAlgIndependentElements(
    Gens::Assoc, Relations::Assoc, m::RngIntElt
    : IdealClassesSupport := false) -> SeqEnum[ModFrmHilDElt], BoolElt
{Search through degrees in the quotient ring defined by Gens and Relations to find m
linearly independent forms of the same degree as candidates for algebraic independence.
Returns the candidates and whether enough were found.}

  R := ConstructWeightedPolynomialRing(Gens);
  I := ConstructIdeal(R, Relations);

  gen_weights := Sort(SetToSequence(Keys(Gens)));
  max_degree := Maximum(gen_weights) * m;

  for d := Minimum(gen_weights) to max_degree by 2 do
    kbase := MonomialGenerators(R, I, d);
    if #kbase lt m then
      continue;
    end if;

    // Evaluate monomials to get actual forms
    forms := EvaluateMonomials(Gens, kbase);

    // Find m linearly independent forms
    mat := CoefficientsMatrix(forms : IdealClasses := IdealClassesSupport);
    pivots := PivotRows(mat);

    if #pivots ge m then
      for comb in Subsets(Set(pivots), m) do
        candidate := [forms[i] : i in Sort(Setseq(comb))];
        if AlgebraicallyIndependent(candidate : IdealClassesSupport := IdealClassesSupport) then
          return candidate, true;
        end if;
      end for;
    end if;
  end for;

  return [], false;
end intrinsic;


intrinsic CertifyAlgIndependent(Gens::Assoc, Relations::Assoc, m::RngIntElt
    : IdealClassesSupport := false, MaxAttempts := 200) -> BoolElt
{Certify that the graded ring defined by Gens and Relations contains m algebraically
independent forms of equal weight (so the associated variety has dimension m-1), using
the Jacobian criterion. Unlike CandidateAlgIndependentElements, which returns only the
first equal-degree set, this tries successive candidate sets -- higher degrees, and
different m-subsets of the linearly independent forms at each degree -- until one is
certified. This avoids spurious failures at a fixed precision when the first candidate
set happens to have a Jacobian that vanishes to high order; a non-degenerate set is
certified from its low-order coefficients, which are already reliable. Returns whether a
certificate was found; at most MaxAttempts Jacobian checks are performed.}

  R := ConstructWeightedPolynomialRing(Gens);
  I := ConstructIdeal(R, Relations);

  gen_weights := Sort(SetToSequence(Keys(Gens)));
  max_degree := Maximum(gen_weights) * m;

  attempts := 0;
  for d := Minimum(gen_weights) to max_degree by 2 do
    kbase := MonomialGenerators(R, I, d);
    if #kbase lt m then
      continue;
    end if;

    forms := EvaluateMonomials(Gens, kbase);
    mat := CoefficientsMatrix(forms : IdealClasses := IdealClassesSupport);
    pivots := PivotRows(mat);
    if #pivots lt m then
      continue;
    end if;

    // Cap the pool so the subset enumeration stays small; the first linearly
    // independent forms already give enough distinct candidate sets.
    K := Min(#pivots, m + 8);
    indep := [forms[pivots[i]] : i in [1..K]];
    pool := {x : x in [1..K]};
    for choice in Subsets(pool, m) do
      cands := [indep[i] : i in Sort(SetToSequence(choice))];
      if AlgebraicallyIndependent(cands : IdealClassesSupport := IdealClassesSupport) then
        return true;
      end if;
      attempts +:= 1;
      if attempts ge MaxAttempts then
        return false;
      end if;
    end for;
  end for;

  return false;
end intrinsic;


intrinsic ApproximateGradedRing(M::ModFrmHilDGRng, N::RngOrdIdl, B::RngIntElt
    : IdealClassesSupport := false, Alg := "Standard",
      NumberOfTraceForms := 0,
      Symmetric := false,
      JacobianGenerator := false,
      PrecomputedGens := AssociativeArray()) -> Tup
{Generator, relation and monomial associative arrays for level N in M, indexed
by parallel weight.
Generator weights are at most B; relation weights are at most 2*B.
IdealClassesSupport (default false) restricts generators to the listed components;
false includes all narrow ideal classes.
Alg (default "Standard") selects the ComplementBasis algorithm.
NumberOfTraceForms (default 0) is the number of trace forms used in basis completion.
Symmetric (default false) requires invariance under base-field automorphisms.
JacobianGenerator (default false) enables positive parallel-weight Jacobians
when the ordinary class number is one and Symmetric is false.
PrecomputedGens (default AssociativeArray()) supplies complete generator lists indexed by weight.
See also ConstructGeneratorsAndRelations, HilbertModularVariety}
  return ConstructGeneratorsAndRelations(M, N, B, 2*B
      : IdealClassesSupport := IdealClassesSupport,
        Alg := Alg,
        NumberOfTraceForms := NumberOfTraceForms,
        Symmetric := Symmetric,
        JacobianGenerator := JacobianGenerator,
        PrecomputedGens := PrecomputedGens);
end intrinsic;


DomainProofFormat := recformat<
  Ideal, Status, Method, Steps, Parameters, Point, LinearForm,
  CharacteristicPolynomial
>;

function sparse_graded_domain_parameters(I, budget)
  R := Generic(I);
  d := Dimension(I);
  if d le 0 then
    return [R | ];
  end if;
  weights := Sort(Setseq({WeightedDegree(R.i) : i in [1..Rank(R)]}));
  weightIndices := [[i : i in [1..Rank(R)] | WeightedDegree(R.i) eq w] : w in weights];
  H := HilbertSeries(I);
  t := Parent(H).1;
  patterns := [];
  indices := [1 : i in [1..d]];
  while true do
    degrees := [weights[i] : i in indices];
    // A finite parameter quotient makes H times these factors a polynomial.
    if Degree(Denominator(H * &*[1 - t^w : w in degrees])) eq 0 then
      Append(~patterns, <&*degrees, indices>);
    end if;
    j := d;
    while j gt 0 and indices[j] eq #weights do
      j -:= 1;
    end while;
    if j eq 0 then
      break;
    end if;
    next := indices[j] + 1;
    for k in [j..d] do
      indices[k] := next;
    end for;
  end while;
  Sort(~patterns);
  checked := 0;
  for phase in [1..2] do
    pools := [* *];
    for inds in weightIndices do
      pool := [[i] : i in inds];
      if phase eq 2 then
        for size in [2..#inds] do
          pool cat:= Sort([Sort(Setseq(s)) : s in Subsets(Seqset(inds), size)]);
        end for;
      end if;
      Append(~pools, pool);
    end for;
    for p in patterns do
      indices := [1];
      while #indices gt 0 do
        j := #indices;
        if indices[j] gt #pools[p[2][j]] then
          Prune(~indices);
          if #indices gt 0 then
            indices[#indices] +:= 1;
          end if;
        elif j lt d then
          Append(~indices, p[2][j] eq p[2][j + 1] select indices[j] + 1 else 1);
        else
          supports := [pools[p[2][k]][indices[k]] : k in [1..d]];
          indices[d] +:= 1;
          if phase eq 2 and &and[#s eq 1 : s in supports] then
            continue;
          end if;
          mat := Matrix(Rationals(),
              [[j in s select 1 else 0 : j in [1..Rank(R)]] : s in supports]);
          if Rank(mat) lt d then
            continue;
          end if;
          fs := [R | &+[R.i : i in s] : s in supports];
          if checked ge budget then
            return [R | ];
          end if;
          checked +:= 1;
          // Partial dimension checks can cost much more than a finite quotient.
          if Dimension(I + ideal<R | fs>) eq 0 then
            return fs;
          end if;
        end if;
      end while;
    end for;
  end for;
  return [R | ];
end function;

function GradedDomainParameters(I, attempts)
  sparse := sparse_graded_domain_parameters(I, 64*attempts);
  if #sparse gt 0 then
    return sparse;
  end if;
  R := Generic(I);
  fs := [R | ];
  J := I;
  d := Dimension(I);
  weights := Sort(Setseq({WeightedDegree(R.i) : i in [1..Rank(R)]}));
  for degree in weights do
    mons := MonomialsOfWeightedDegree(R, degree);
    for trial in [1..attempts] do
      f := &+[Random(-3,3)*m : m in mons];
      K := J + ideal<R | f>;
      if Dimension(K) eq Dimension(J)-1 then
        Append(~fs, f);
        J := K;
        if #fs eq d then
          return fs;
        end if;
      end if;
    end for;
  end for;

  // Greedy low-weight choices can prevent completion. Restart with whole
  // systems, allowing different weights and repeated weights among d parameters.
  if d le 0 or attempts eq 0 then
    return [R | ];
  end if;
  patterns := [Sort([((i-1) mod #weights)+1 : i in [1..d]])];
  indices := [1 : i in [1..d]];
  while #patterns lt #weights do
    if #Seqset(indices) gt 1 and indices notin patterns then
      Append(~patterns, indices);
    end if;
    j := d;
    while j gt 0 and indices[j] eq #weights do
      j -:= 1;
    end while;
    if j eq 0 then
      break;
    end if;
    next := indices[j]+1;
    for k in [j..d] do
      indices[k] := next;
    end for;
  end while;
  monomials := [MonomialsOfWeightedDegree(R, degree) : degree in weights];
  for pattern in patterns do
    for trial in [1..attempts] do
      fs := [R | &+[Random(-3,3)*m : m in monomials[i]] : i in pattern];
      if Dimension(I + ideal<R | fs>) eq 0 then
        return fs;
      end if;
    end for;
  end for;
  return [R | ];
end function;

intrinsic CertifyGradedDomain(I::RngMPol
    : Parameters := [], ParameterAttempts := 4, SpecializationAttempts := 4,
      PrimeTimeLimit := 30) -> BoolElt, Rec
{Prove that a positive graded Q-algebra R/I is a domain. Return a boolean and
an exact proof record tied to I, with Status "domain proved", "not a domain", or
"domain unproved". Try factorization, complete intersection normality, and a
Cohen-Macaulay specialization, then IsPrime in a separate Magma process with a
PrimeTimeLimit in seconds (zero skips it). Parameters may supply a homogeneous
system of parameters. With ParameterAttempts positive, first try distinct
generators, then nonempty sums of generators of the same weight, filling the dimension.
Test at most 64*ParameterAttempts sparse quotients. If none is finite within this
budget, try ParameterAttempts choices per variable weight,
then at most ParameterAttempts times the number of distinct weights whole systems.
These cycle through distinct weights to fill the dimension, followed by other
weight multisets of that length.
The record stores each attempted criterion and its evidence.}
  R := Generic(I);
  require BaseRing(R) cmpeq Rationals() : "Expected a polynomial ring over Q";
  require &and[WeightedDegree(R.i) gt 0 : i in [1..Rank(R)]] and IsHomogeneous(I) :
    "Expected a positive graded homogeneous ideal";
  require Type(ParameterAttempts) eq RngIntElt and ParameterAttempts ge 0 and
      Type(SpecializationAttempts) eq RngIntElt and SpecializationAttempts ge 0 and
      Type(PrimeTimeLimit) eq RngIntElt and PrimeTimeLimit ge 0 :
    "Expected nonnegative attempt counts and an integer time limit";
  proof := rec<DomainProofFormat | Ideal := I, Status := "domain unproved",
      Method := "", Steps := [* *], Parameters := [R | ], Point := []>;
  if 1 in I then
    proof`Status := "not a domain";
    Append(~proof`Steps, <"proper ideal", "failed", 1>);
    return false, proof;
  end if;
  rels := MinimalBasis(Scheme(AffineSpace(R), Basis(I)));
  if #rels eq 0 then
    proof`Status := "domain proved";
    proof`Method := "polynomial ring";
    Append(~proof`Steps, <"polynomial ring", "proved", 0>);
    return true, proof;
  end if;
  if #rels eq 1 then
    factors := Factorization(rels[1]);
    proved := #factors eq 1 and factors[1][2] eq 1;
    proof`Status := proved select "domain proved" else "not a domain";
    proof`Method := "hypersurface factorization";
    Append(~proof`Steps, <proof`Method, proof`Status, factors>);
    return proved, proof;
  end if;
  Append(~proof`Steps, <"hypersurface factorization", "not applicable", #rels>);

  d := Dimension(I);
  c := Rank(R)-d;
  if #rels eq c then
    J := JacobianMatrix(rels);
    singular := I + ideal<R | Minors(J,c)>;
    sdim := Dimension(singular);
    Append(~proof`Steps, <"complete intersection normality", "singular locus dimension", sdim>);
    // A complete intersection is S2. R1 gives normality, and positive grading
    // with degree-zero part Q makes a normal ring connected, hence a domain.
    if sdim le d-2 then
      proof`Status := "domain proved";
      proof`Method := "complete intersection normality";
      return true, proof;
    end if;
  else
    Append(~proof`Steps, <"complete intersection normality", "not applicable", <#rels,c>>);
  end if;

  fs := [R | f : f in Parameters];
  require #fs eq 0 or (#fs eq d and &and[f ne 0 and IsHomogeneous(f) and
      WeightedDegree(f) gt 0 : f in fs]) : "Expected a homogeneous system of parameters";
  if #fs eq 0 and ParameterAttempts gt 0 then
    fs := GradedDomainParameters(I, ParameterAttempts);
  end if;
  proof`Parameters := fs;
  if #fs eq d and d gt 0 then
    J := I + ideal<R | fs>;
    finite := Dimension(J) eq 0;
    Append(~proof`Steps, <"homogeneous parameters", "finite quotient", finite>);
    if finite then
      H := HilbertSeries(I);
      t := Parent(H).1;
      target := H * &*[1-t^WeightedDegree(f) : f in fs];
      HJ := HilbertSeries(J);
      cm := HJ eq target;
      Append(~proof`Steps, <"Cohen-Macaulay Hilbert series", "identity", <HJ,target,cm>>);
      if cm then
        r := Dimension(quo<R | J>);
        for trial in [1..SpecializationAttempts] do
          point := [Rationals() | Random(1,7) : f in fs];
          fiber := quo<R | I + ideal<R | [fs[i]-point[i] : i in [1..d]]>>;
          if not HasFiniteDimension(fiber) or Dimension(fiber) ne r then
            Append(~proof`Steps, <"specialization", "fiber rank mismatch", point>);
            continue;
          end if;
          y := &+[Random(-3,3)*R.i : i in [1..Rank(R)]];
          chi := CharacteristicPolynomial(RepresentationMatrix(fiber!y));
          irreducible := IsIrreducible(chi);
          Append(~proof`Steps, <"specialization", "irreducible characteristic polynomial",
              <point,y,chi,irreducible>>);
          // The Hilbert-series identity makes A free over Q[fs]. A monic
          // generic factorization would specialize to a factorization of chi.
          if irreducible then
            proof`Status := "domain proved";
            proof`Method := "Cohen-Macaulay specialization";
            proof`Point := point;
            proof`LinearForm := y;
            proof`CharacteristicPolynomial := chi;
            return true, proof;
          end if;
        end for;
      end if;
    end if;
  else
    Append(~proof`Steps, <"homogeneous parameters", "not found", ParameterAttempts>);
  end if;

  if PrimeTimeLimit eq 0 then
    Append(~proof`Steps, <"IsPrime", "budget exhausted", PrimeTimeLimit>);
    return false, proof;
  end if;
  // Alarm terminates its process. Keep it in a child so expiry cannot kill
  // the caller or turn an unfinished primality computation into a certificate.
  // Magma's launcher exports MAGMA_CMD, so the child need not be on PATH.
  input := Sprintf("Alarm(%o); SetNthreads(1); R<[x]> := %m; I := ideal<R | %m>;\n",
      PrimeTimeLimit, R, rels);
  input cat:= "if IsPrime(I) then print \"HMF_DOMAIN_PRIME\"; else print \"HMF_DOMAIN_COMPOSITE\"; end if; quit;\n";
  try
    output := Split(Pipe("\"${MAGMA_CMD:-magma}\" -b", input), "\n");
  catch e
    output := [Sprint(e)];
  end try;
  if "HMF_DOMAIN_PRIME" in output then
    proof`Status := "domain proved";
    proof`Method := "IsPrime";
    Append(~proof`Steps, <"IsPrime", "proved", PrimeTimeLimit>);
    return true, proof;
  elif "HMF_DOMAIN_COMPOSITE" in output then
    proof`Status := "not a domain";
    proof`Method := "IsPrime";
    Append(~proof`Steps, <"IsPrime", "not a domain", PrimeTimeLimit>);
  else
    Append(~proof`Steps, <"IsPrime", "no result within budget", <PrimeTimeLimit,output>>);
  end if;
  return false, proof;
end intrinsic;


intrinsic HilbertModularVariety(F::FldNum, N::RngOrdIdl
    : MaxB := 100, Alg := "Standard",
      NumberOfTraceForms := 0,
      Symmetric := false,
      JacobianGenerator := false,
      GeneratorWeight := 0,
      RelationWeight := 0,
      LowestWeight := 2,
      ComputeNewGenerators := true,
      Precision := 100,
      PrecomputedGens := AssociativeArray(),
      IdealClassesSupport := false,
      DomainPrimeTimeLimit := 30) -> Assoc, SeqEnum, BoolElt, SeqEnum
{An associative array of component presentations for level N over the totally
real field F, corresponding schemes, a certification flag, and per-component domain proofs.
Certification requires algebraic independence, agreement with the Hilbert series from the dimension formula, and an exact domain proof for every component.
Presentations are keyed by component ideal and contain generator, relation
and monomial arrays indexed by parallel weight.
MaxB (default 100) bounds the search and certification weights, with an error
if no Hilbert-series match exists within the bound.
Alg (default "Standard") selects the ComplementBasis algorithm.
NumberOfTraceForms (default 0) is the number of trace forms used in basis completion.
Symmetric (default false) requires invariance under base-field automorphisms.
JacobianGenerator (default false) enables positive parallel-weight Jacobians
when the ordinary class number is one and Symmetric is false.
GeneratorWeight (default 0), when positive, bounds generator weights and gives uncertified presentations.
RelationWeight (default 0) bounds relation weights when GeneratorWeight is positive; 0 uses twice GeneratorWeight.
LowestWeight (default 2) is the initial generator weight when GeneratorWeight is positive and must be 2.
ComputeNewGenerators (default true) searches for missing generators when GeneratorWeight is positive.
Precision (default 100) is the minimum expansion precision when GeneratorWeight is positive.
PrecomputedGens (default AssociativeArray()) supplies complete generator lists indexed by weight.
IdealClassesSupport (default false) restricts presentations to the listed components;
false includes all narrow ideal classes, and strict subsets require F real quadratic.
DomainPrimeTimeLimit (default 30) bounds each fallback IsPrime call in seconds; zero skips it.
See also ConstructGeneratorsAndRelations, ApproximateGradedRing, CertifyGradedDomain}


  require Type(DomainPrimeTimeLimit) eq RngIntElt and DomainPrimeTimeLimit ge 0 :
    "Expected a nonnegative integer DomainPrimeTimeLimit";
  n := Degree(F);
  ZF := Integers(F);

  M_temp := GradedRingOfHMFs(F, 1);
  if IdealClassesSupport cmpeq false then
    comps := NarrowClassGroupReps(M_temp);
  else
    comps := IdealClassesSupport;
  end if;

  // Explicit-bounds mode (formerly the 4-arg HilbertModularVariety overload):
  // one direct computation per component at the given weights, no B-search and
  // no certification. For narrow class number 1 this reproduces the old 4-arg result.
  if GeneratorWeight gt 0 then
    relW := (RelationWeight gt 0) select RelationWeight else 2*GeneratorWeight;
    prec := Max(Precision, ComputePrecisionFromHilbertSeries(N, GeneratorWeight));
    R := GradedRingOfHMFs(F, prec);
    comp_data := AssociativeArray();
    schemes := [];
    for bb in comps do
      dict := ConstructGeneratorsAndRelations(R, N, GeneratorWeight, relW
          : LowestWeight := LowestWeight, Alg := Alg, IdealClassesSupport := [bb],
            Symmetric := Symmetric, JacobianGenerator := JacobianGenerator,
            NumberOfTraceForms := NumberOfTraceForms,
            ComputeNewGenerators := ComputeNewGenerators, PrecomputedGens := PrecomputedGens);
      comp_data[bb] := dict;
      Append(~schemes, MakeScheme(dict[1], dict[2]));
    end for;
    return comp_data, schemes, false, [];
  end if;

  // PHASE 1: Find B_0 where Hilbert series matches
  B_0 := 0;
  comp_data := AssociativeArray();

  for B := 2 to MaxB by 2 do
    vprintf HilbertModularForms : "HilbertModularVariety Phase 1: B = %o\n", B;

    prec := ComputePrecisionFromHilbertSeries(N, 2*B);
    M := GradedRingOfHMFs(F, prec);

    // Compute per-component approximate graded rings
    for bb in comps do
      dict := ApproximateGradedRing(M, N, B
          : IdealClassesSupport := [bb], Alg := Alg,
            NumberOfTraceForms := NumberOfTraceForms,
            Symmetric := Symmetric,
            JacobianGenerator := JacobianGenerator,
            PrecomputedGens := PrecomputedGens);
      comp_data[bb] := dict;
    end for;

    // Build ideals from per-component data
    Is := [];
    for bb in comps do
      Gens_bb := comp_data[bb][1];
      Rels_bb := comp_data[bb][2];
      R_bb := ConstructWeightedPolynomialRing(Gens_bb);
      I_bb := ConstructIdeal(R_bb, Rels_bb);
      Append(~Is, I_bb);
    end for;

    sane, H_trace, H_test := HilbertSeriesSanityCheck(M, N, Is
        : IdealClassesSupport := comps);

    if sane then
      B_0 := B;
      vprintf HilbertModularForms : "HilbertModularVariety Phase 1 complete: B_0 = %o\n", B_0;
      break;
    else
      vprintf HilbertModularForms : "HilbertModularVariety Phase 1: HS mismatch at B = %o\n", B;
      vprintf HilbertModularForms : "  dimension formula: %o\n", H_trace;
      vprintf HilbertModularForms : "  computed:          %o\n", H_test;
    end if;
  end for;

  require B_0 ne 0 : Sprintf("HilbertModularVariety: failed to find matching Hilbert series up to MaxB = %o", MaxB);

  // Build schemes from the final data
  schemes := [];
  for bb in comps do
    S := MakeScheme(comp_data[bb][1], comp_data[bb][2]);
    Append(~schemes, S);
  end for;

  domain_proofs := [];

  // PHASE 2: Certify via algebraic independence (Jacobian check)
  for B := B_0 to MaxB by 2 do
    vprintf HilbertModularForms : "HilbertModularVariety Phase 2: B = %o\n", B;

    if B gt B_0 then
      // Recompute with higher weight bound for more relations
      prec := ComputePrecisionFromHilbertSeries(N, 2*B);
      M := GradedRingOfHMFs(F, prec);
      for bb in comps do
        dict := ApproximateGradedRing(M, N, B
            : IdealClassesSupport := [bb], Alg := Alg,
              NumberOfTraceForms := NumberOfTraceForms,
              Symmetric := Symmetric,
              JacobianGenerator := JacobianGenerator,
              PrecomputedGens := PrecomputedGens);
        comp_data[bb] := dict;
      end for;
      schemes := [];
      for bb in comps do
        S := MakeScheme(comp_data[bb][1], comp_data[bb][2]);
        Append(~schemes, S);
      end for;
    end if;

    domain_proofs := [];
    all_certified := true;
    for bb in comps do
      if not CertifyAlgIndependent(comp_data[bb][1], comp_data[bb][2], n + 1
          : IdealClassesSupport := [bb]) then
        vprintf HilbertModularForms : "HilbertModularVariety Phase 2: no certified candidate set on component %o\n", bb;
        all_certified := false;
        break;
      end if;
    end for;

    if all_certified then
      sane, H_trace, H_test := HilbertSeriesSanityCheck(M, N, schemes
          : IdealClassesSupport := comps);
      if not sane then
        vprintf HilbertModularForms : "HilbertModularVariety Phase 2: HS mismatch at B = %o\n", B;
        vprintf HilbertModularForms : "  dimension formula: %o\n", H_trace;
        vprintf HilbertModularForms : "  computed:          %o\n", H_test;
        continue;
      end if;

      domain_proofs := [];
      for S in schemes do
        proved, proof := CertifyGradedDomain(Ideal(S) : PrimeTimeLimit := DomainPrimeTimeLimit);
        Append(~domain_proofs, proof);
        vprintf HilbertModularForms : "HilbertModularVariety: %o (%o) at B = %o\n",
            proof`Status, proof`Method, B;
        all_certified and:= proved;
      end for;
      if exists{p : p in domain_proofs | p`Status eq "domain unproved"} then
        return comp_data, schemes, false, domain_proofs;
      end if;
    end if;

    if all_certified then
      vprintf HilbertModularForms : "HilbertModularVariety Phase 2 complete: certified at B = %o\n", B;
      return comp_data, schemes, true, domain_proofs;
    end if;
  end for;

  vprintf HilbertModularForms : "HilbertModularVariety: could not certify the presentation up to MaxB = %o\n", MaxB;
  return comp_data, schemes, false, domain_proofs;
end intrinsic;


/////////////////////////////////////////////////////
//
//    Generator bound.
//
/////////////////////////////////////////////////////

intrinsic GeneratorWeightBound(F::FldNum) -> RngIntElt
{}
    return GeneratorWeightBound(F, 1*MaximalOrder(F));
end intrinsic;

intrinsic GeneratorWeightBound(F::FldNum, N::RngOrdIdl) -> RngIntElt
{}
    return GeneratorWeightBound(CongruenceSubgroup(F, N));
end intrinsic;

intrinsic GeneratorWeightBound(G::GrpHilbert : Experiment:=false) -> Any
{Determine a bound for the maximum weight of a generator in the graded ring of modular forms,
using a Neves-style argument based on the log-canonical sheaf.
When Experiment is true, returns intermediate data (g, hilb, hilbI, Q, poly) for debugging.
Returns -1 if the bound cannot be computed for this field.}

    // The algorithm to compute a degree bound on the generator can be found in the Overleaf
    // document associated to the paper. It proceeds along the following steps.

    // 1. Compute the self-intersection number of the log-canonical sheaf.
    //    NOTE: The Chern numbers of the log canonical are Not Necessarily Integers!
    Lsqed := ChernNumberOfLogCanonical(G, 1);

    // 2. Compute the multiple of the log-canonical sheaf that's an actual line bundle.
    // TODO: Address the special cases after things have been worked out.

    D := Discriminant(BaseField(G));
    if D eq 5 then
	m := 15;
    elif D eq 8 then
	m := 3;
    elif D eq 12 then
	m := 3;
    else
	ell_types := Keys(EllipticPointData(G));
	if <3, 1, 1> in ell_types then
	    m := 3;
	else
	    m := 1;
	end if;
    end if;


    // 3. Compute the genus of a section cut out by `f \in m*L` via adjuction.
    //    NOTE: As is explained in the paper, `L.{Resolution cycles} = 0`.
    deg_can := m * (m+1) * Lsqed;
    g := deg_can/2 + 1;
    degLC := m * Lsqed;

    // 4. Compute the Hilbert series.
    hilb := HilbertSeries(G);
    P<s> := Parent(hilb);
    t := s^2;

    // 5. Use Hilbert series arithmetic to contruct a polynomial measuring the difference
    //    between the Hilbert series and the Hilbert series of the restriction to `Z(f)`.
    hilbI := hilb * t^m;

    Q := 1 + degLC * t/(1-t)^2 + (1-g) * t/(1-t); // Riemann-Roch.
    Q +:= t^m; // The section `f` counts as a generator.


    // 6. The degree of this polynomial reveals the path to victory.
    poly := hilb - hilbI - Q;

    if Experiment then
	return g, hilb, hilbI, Q, poly;
    end if;

    if Denominator(poly) ne 1 then
      return -1;
    end if;

    // The only generators not accounted for in the restriction come from below the weight
    // of the section.
    return Maximum(m, Degree(Numerator(poly)));
end intrinsic;

intrinsic HilbertSeriesSanityCheck(M::ModFrmHilDGRng, NN::RngOrdIdl, Is::SeqEnum[RngMPol]
    : IdealClassesSupport := false) -> BoolElt, FldFunRatUElt, FldFunRatUElt
  {Whether the summed Hilbert series of the ideals Is equals the dimension
  formula for M at level NN, followed by the formula series and the summed series.
  IdealClassesSupport (default false) selects component representatives; false includes
  all components, and strict subsets require a real quadratic base field.
  See also HilbertSeries}
  if IdealClassesSupport cmpeq false then
    support := NarrowClassGroupReps(M);
  else
    support := IdealClassesSupport;
  end if;
  reps := SequenceToSet(NarrowClassGroupReps(M));
  support_set := SequenceToSet(support);
  require #support gt 0 and support_set subset reps :
      "IdealClassesSupport must be a nonempty subset of the component representatives";

  if support_set eq reps then
    H_trace := HilbertSeries(M, NN);
  else
    F := BaseField(M);
    require IsRealQuadraticField(F) :
        "Component Hilbert series require a real quadratic base field";
    Q<t> := FunctionField(Rationals());
    // HilbertSeries(Gamma) indexes weight 2m by t^m.
    H_trace := &+[Q | Evaluate(HilbertSeries(CongruenceSubgroup("GL+", "Gamma0", F, NN, bb)), t^2)
        : bb in support];
  end if;
  H_test := &+[HilbertSeries(I) : I in Is];
  vprintf HilbertModularForms: "series from dimension formula = %o\n", H_trace;
  vprintf HilbertModularForms: "series from computed graded ring= %o\n", H_test;
  return H_test eq H_trace, H_trace, H_test;
end intrinsic;

intrinsic HilbertSeriesSanityCheck(M::ModFrmHilDGRng, NN::RngOrdIdl, Rs::SeqEnum[RngMPolRes]
    : IdealClassesSupport := false) -> BoolElt, FldFunRatUElt, FldFunRatUElt
  {Whether the summed Hilbert series of the graded rings Rs equals the dimension
  formula for M at level NN, followed by the formula series and the summed series.
  IdealClassesSupport (default false) selects component representatives; false includes
  all components, and strict subsets require a real quadratic base field.
  See also HilbertSeries}
  return HilbertSeriesSanityCheck(M, NN, [PreimageIdeal(ideal<R | 0>) : R in Rs]
      : IdealClassesSupport := IdealClassesSupport);
end intrinsic;

intrinsic HilbertSeriesSanityCheck(M::ModFrmHilDGRng, NN::RngOrdIdl, Ss::SeqEnum[Sch]
    : IdealClassesSupport := false) -> BoolElt, FldFunRatUElt, FldFunRatUElt
  {Whether the summed Hilbert series of the schemes Ss equals the dimension
  formula for M at level NN, followed by the formula series and the summed series.
  IdealClassesSupport (default false) selects component representatives; false includes
  all components, and strict subsets require a real quadratic base field.
  See also HilbertSeries}
  return HilbertSeriesSanityCheck(M, NN, [Ideal(S) : S in Ss]
      : IdealClassesSupport := IdealClassesSupport);
end intrinsic;
