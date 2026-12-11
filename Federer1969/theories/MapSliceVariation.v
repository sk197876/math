(** Federer (1969), 4.3.1, p. 436: the variation estimate behind

      [T restricted f^# phi](psi) <= Lip(f|K)^n ||T|| [(||phi|| o f) ||psi||]

    for T in F_(m,K)(U) with M(T) < infinity.  Federer proves it "by
    approximation starting with the case when f and phi are of class
    infinity".  We take the smoothing g_i of 4.1.14, p. 370, with
    ||Dg_i|| <= Lip(f|K) near K (2.10.43), apply the smooth estimate of
    MapSliceSmoothBound.v to g_i#(T restricted psi), and pass to the
    limit with the compact test bounds used for 4.1.14, p. 371.  The
    result is the measure inequality

      ||f#(T restricted psi)|| <= f#(||T|| restricted Lip(f|K)^n ||psi||).
*)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormScalarClassZeroTopology NormClassOneUP NormClassZeroTopology
  NormClassHigherRestriction NormRegularity NormOpenDomainLaws
  NormMetricContinuity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct LipschitzUP
  LipschitzBasic OpenLocalLipschitzCompact SmoothCompactSet
  SmoothCompactInteriorThickening RealMetricBackground MetricSubsetBackground
  MetricProductBackground IsotropyGroupTopology CompactWeightedImageUniform
  CompactCarriedContinuousIntegral CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMassSealed CurrentMassRepresentation
  CurrentIntegrationCriterion CurrentRadonSupport CurrentOpenRestriction
  CurrentOpenRestrictionMass CurrentOpenRestrictionVariation
  CurrentCompactMapProper CurrentCompactPushforwardAlgebra
  CurrentProperSupportDomain CurrentMapDifferential EuclideanHomOperator
  NormalisedCurrentSealed FlatCurrentsUP FlatCurrentFinite
  CurrentLipschitzCompactImage CurrentCompactLipschitzPushforwardUP
  CurrentCompactLipschitzPushforwardSealed
  CurrentCompactLipschitzImageChosenApproximation CurrentFlatOpenRestriction
  CurrentFlatSequenceLimits CurrentSmoothApproximationUP
  CurrentCompactSmoothApproximationUP CurrentCompactSmoothApproximation
  CurrentCompactSmoothApproximationOriginal CurrentContinuousPushforwardWeight
  CurrentWeakCompactTestBounds CurrentContraction FlatCurrentSmoothContraction
  FunctionLatticeUP CompactSupportFunctionUP RadonCompactScalarIntegral
  DistributionVariationDomain DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP SmoothFunctionSpaceUP
  SmoothTestSpaces MeasureUP MeasureBasic MeasureDensity MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionBasic
  AlternatingForms SmoothTestEvaluation MapSliceSmoothBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceWeightedLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variables (U:set X) (V:set Y).
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Local Notation VT:=(current_domain R nu V).
Local Notation UM:=(metric_subset (U:set XT)).
Local Notation VM:=(metric_subset (V:set YT)).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Hypothesis hFinite:(@CurrentMass.value R h2 n m U hU T< +oo)%E.
Variable K:smooth_compact_set hNX U.
Hypothesis hSupport:@current_support R h2 n U hU m T `<=`
  smooth_compact_carrier K.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Let hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
Let hm:=distribution_representation_measure hBase.
Let hr:=distribution_representation_radon hBase.
Variable f:X->Y.
Hypothesis hImage:forall x,U x->V (f x).
Hypothesis hf:norm_class_zero NX NY U f.
Variable sigma:X->R^o.
Hypothesis hSigma:norm_class_zero NX (fun t:R^o=>`|t|) U sigma.
Variable g:nat->X->Y.
Hypothesis hImages:forall i x,U x->V (g i x).
Hypothesis hSmooth:forall i,norm_class_all_orders hNX hNY U (g i).
Hypothesis hUniform:forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->
  forall x,smooth_compact_carrier K x->NY (g i x-f x)<eps.
Local Notation fU:=(@current_map_on_domain R n nu U V f hImage).
Local Notation giU i:=(@current_map_on_domain R n nu U V (g i) (hImages i)).

(** Source for [map_slice_weighted_integral_limit]: if g_i -> f
    uniformly on K, then int h(g_i x) sigma(x) d||T|| x ->
    int h(f x) sigma(x) d||T|| x for continuous sigma and every
    continuous h with compact support, as used in the approximation of
    Federer 4.3.1, p. 436 (compare 4.1.14, p. 371).  Supporting
    lemma. *)
Theorem map_slice_weighted_integral_limit (h:VT->R) (b:R):
  positive_function_lattice (@compactly_supported_continuous_functions R VT)
    h->
  is_measure_integral mu
    (real_total_integrand (fun x=>h (fU x)*sigma (set_val x))) b%:E->
  exists a:nat->R,
    (forall i,is_measure_integral mu
      (real_total_integrand (fun x=>h (giU i x)*sigma (set_val x)))
      (a i)%:E) /\
    forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->`|a i-b|<eps.
Proof.
move=>hH hIntegral.
pose KT:set UT:=set_val @^-1` smooth_compact_carrier K.
have hKT:compact KT:=@set_type_compact_preimage XT U
  (smooth_compact_carrier K) (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hCarried:mu (~` KT)=0.
  apply:(@measure_null_subset R UT mu hm _
    [set x:UT|~@current_support R h2 n U hU m T (set_val x)]).
  - move=>x hOff hS.
    have hKx:KT x:=@hSupport (set_val x) hS.
    exact (hOff hKx).
  - exact:(@current_radon_outside_support_null R h2 n m U hU T hT).
have hMassFinite:mu setT \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm setT)).
  by rewrite -(@current_represented_mass_total R h2 n m U hU T hT).
have hMass:mu setT=(fine (mu setT))%:E:=esym (fineK hMassFinite).
have hFContinuous:=@current_map_on_domain_continuous R n nu U V f hImage hf.
pose s (x:UT):R^o:=sigma (set_val x).
have hSContinuous:continuous s.
  exact:(@norm_class_zero_scalar_restriction_continuous R X NX hNX U sigma
    hSigma).
pose pair (x:UT):metric_product VM (real_line_metric R):=(fU x,s x).
have hPairContinuous:continuous pair.
  move=>x;exact:cvg_pair (@hFContinuous x) (@hSContinuous x).
have hImageCompact:compact (pair @` KT).
  exact:continuous_compact (continuous_subspaceT hPairContinuous) hKT.
have hMapUniform:forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->
    forall x,KT x->mdist (giU i x:VM) (fU x:VM)<eps.
  move=>eps hEps;have[N hN]:=@hUniform eps hEps.
  exists N=>i hi x hx.
  change (is_true (NY (g i (set_val x)-f (set_val x))<eps)).
  exact:hN i hi (set_val x) hx.
have hZero:forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->
    `|(0:R)|<eps.
  by move=>eps hEps;exists 0%N=>i _;rewrite normr0.
have hWeightsUniform:=@compact_weighted_image_uniform R UT VM KT fU
  (fun i=>giU i) s (fun _=>0) h 1 hImageCompact hH.1.1 hMapUniform hZero.
have hUniformS:forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->
    forall x,KT x->`|h (giU i x)*s x-h (fU x)*s x|<eps.
  move=>eps hEps;have[N hN]:=hWeightsUniform eps hEps.
  exists N=>i hi x hx;have:=hN i hi x hx.
  by rewrite addr0 !expr1.
have hWeightContinuous:forall i,continuous (fun x:UT=>(h (giU i x)*s x:R^o)).
  move=>i.
  have hGi:=@current_map_on_domain_continuous R n nu U V (g i) (hImages i)
    (norm_class_continuous (hSmooth i 0%N)).
  move=>x.
  exact:(@cvgM R UT (nbhs x) (@nbhs_filter UT x)
    (fun y:UT=>h (giU i y)) s (h (giU i x)) (s x)
    (@continuous_comp UT VT (real_line_metric R) (fun y=>giU i y)
      h x (@hGi x) (hH.1.1 (giU i x))) (@hSContinuous x)).
exact:(@compact_carried_continuous_integral_limit R UM mu hm hr
  (fine (mu setT)) hMass KT hKT hCarried
  (fun i x=>h (giU i x)*s x) (fun x=>h (fU x)*s x) b hWeightContinuous
  hIntegral hUniformS).
Qed.
End MapSliceWeightedLimit.

Section MapSliceImageVariation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R N U).
Local Notation VT:=(current_domain R n Full).
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Variable K:smooth_compact_set hNX U.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_integration_representable_current R h2 N (k+n) U hU T.
Hypothesis hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T.
Hypothesis hFinite:(@CurrentMass.value R h2 N (k+n) U hU T< +oo)%E.
Variable chi:@current_test_space R h2 N U hU k.
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation T':=(@current_contraction R h2 N k n U hU (inc k chi) T).
Let hT'Flat:=@flat_current_smooth_contraction_supported R h2 N k n U hU K
  (inc k chi) T hFlat.
Local Notation Q:=(@CurrentCompactLipschitzPushforward.value R h2 N n n U
  Full hU hFull f hImage hLocal K T' hT'Flat).
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation mu:=(@NormalisedCurrent.measure R h2 N (k+n) U hU T hT).
Local Notation fU:=(@current_map_on_domain R N n U Full f hImage).
Local Notation wX:=(fun x:X=>(L^+n*@current_form_comass R h2 N k
  (@current_test_value R h2 N U hU k chi x):R^o)).
Local Notation weight:=(fun x:UT=>wX (set_val x)).
Local Notation targetWeight:=(measure_pushforward fU
  (measure_with_density mu (real_total_integrand weight))).

(** Source for [map_slice_weight_class_zero]: the weight
    x |-> Lip(f|K)^n ||psi(x)|| is continuous, Federer 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_weight_class_zero:
  norm_class_zero NX (fun t:R^o=>`|t|) U wX.
Proof.
have hPsi:@norm_class_zero R X (A_m X R^o k) NX
    (@current_form_comass R h2 N k) U (@current_test_value R h2 N U hU k chi).
  exact:(norm_class_continuous
    (@smooth_test_value_smooth R X (A_m X R^o k) NX
      (@current_form_comass R h2 N k) hNX
      (@current_form_comass_real_norm R h2 N k) U
      (@current_smooth_space R h2 N U hU k)
      (@current_smooth_value R h2 N U hU k)
      (@current_smooth_space_laws R h2 N U hU k) chi 0%N)).
move=>a ha;have[hInt hCont]:=hPsi a ha;split;first exact:hInt.
move=>e he.
pose c:=`|L^+n|+1.
have hc:0<c:=ltr_wpDl (normr_ge0 _) ltr01.
have[d [hd hD]]:=hCont (e/c) (divr_gt0 he hc).
exists d;split=>// h hah hh.
have hS:=hD h hah hh.
rewrite -mulrBr normrM.
have hB:=@real_norm_change_bound R (A_m X R^o k)
  (@current_form_comass R h2 N k) (@current_form_comass_real_norm R h2 N k)
  (@current_test_value R h2 N U hU k chi (a+h))
  (@current_test_value R h2 N U hU k chi a).
apply:le_lt_trans (ler_wpM2l (normr_ge0 _) hB) _.
apply:le_lt_trans (ler_wpM2l (normr_ge0 _) (ltW hS)) _.
have hLt:`|L^+n|<c by rewrite /c ltrDl ltr01.
have hE:c*(e/c)=e by rewrite mulrC divfK// lt0r_neq0.
rewrite -[X in _<X]hE.
by rewrite ltr_pM2r// divr_gt0.
Qed.

(** Source for [map_slice_image_variation]: for T in F_(m,K)(U) with
    M(T) < infinity and psi in D^(m-n)(U),
    ||f#(T restricted psi)|| <= f#(||T|| restricted Lip(f|K)^n ||psi||),
    the measure form of the estimate
    "[T restricted f^# phi](psi) <= Lip(f|K)^n ||T||[(||phi|| o f)
    ||psi||]" of Federer 4.3.1, p. 436, obtained "by approximation
    starting with the case when f and phi are of class infinity".
    The image f#(T restricted psi) is the 4.1.14 image of the flat
    chain T restricted psi in F_(n,K)(U).  Direct formalisation. *)
Theorem map_slice_image_variation:
  @is_integration_representable_current R h2 n n Full hFull Q /\
  forall hRepresented:@is_integration_representable_current R h2 n n Full
      hFull Q,
    forall B,(@NormalisedCurrent.measure R h2 n n Full hFull Q hRepresented B
      <=targetWeight B)%E.
Proof.
have hFClass:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  U f hU hLocal.
have hSupport:=@flat_current_supported_support R h2 N (k+n) U hU K T hFlat.
have hCompact:=@flat_supported_current_compact R h2 N (k+n) U hU K T hFlat.
have hProper:=@current_compact_map_proper R h2 N n (k+n) U Full hU T f
  hImage hFClass hCompact.
have[L' [Z [g [hLeast' hApprox]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have hLL:=least_metric_lipschitz_unique hLeast' hLeast.
subst L'.
have hL0:=current_compact_smooth_bound_nonnegative hApprox.
have hW:=map_slice_weight_class_zero.
have hWeightContinuous:continuous weight.
  exact:(@norm_class_zero_scalar_restriction_continuous R X NX hNX U wX hW).
have hWeightPositive:forall x:UT,0<=weight x.
  move=>x;apply:mulr_ge0;first exact:exprn_ge0.
  exact:(real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N k).1 _).
pose hTargetMeasure:=@current_continuous_pushforward_weight_measure R h2 N n
  (k+n) U Full hU T hT weight hWeightPositive f hImage.
pose hTargetRadon:=@current_continuous_pushforward_weight_radon R h2 N n
  (k+n) U Full hU hFull T hT weight hWeightContinuous hWeightPositive f
  hImage hFClass hProper.
pose hZ:=current_compact_smooth_domain_open hApprox.
pose hKZ:=current_compact_smooth_domain_contains hApprox.
pose hZU:=@current_compact_smooth_domain_in_domain R N n U Full K f L Z g
  hApprox.
pose KZ:=@current_compact_index_in_open R N U Z K hKZ.
pose S:=@current_open_restriction R h2 N (k+n) Z U hZ hU hZU T.
pose hSFlat:=@flat_current_open_restriction R h2 N (k+n) U Z hU hZ hZU K
  hKZ T hFlat.
have hSSupport:=@flat_current_supported_support R h2 N (k+n) Z hZ KZ S
  hSFlat.
have hSupportZ:forall x,@current_support R h2 N U hU (k+n) T x->Z x.
  move=>x hx;exact:hKZ x (hSupport x hx).
have hSRepresented:=@current_neighbourhood_restriction_representable R h2 N
  (k+n) Z U hZ hU hZU T hT hSupportZ.
have hSFinite:(@CurrentMass.value R h2 N (k+n) Z hZ S< +oo)%E.
  exact:le_lt_trans
    (@current_open_restriction_mass_bound R h2 N (k+n) Z U hZ hU hZU T)
    hFinite.
pose S':=@current_open_restriction R h2 N n Z U hZ hU hZU T'.
pose hS'Flat:=@flat_current_open_restriction R h2 N n U Z hU hZ hZU K hKZ
  T' hT'Flat.
pose hS'Compact:=@flat_supported_current_compact R h2 N n Z hZ KZ S'
  hS'Flat.
pose hG:=@current_compact_smooth_original_approximation R N n U Full K f L
  Z g hApprox.
pose fK:=@current_lipschitz_compact_image R N n U Full hU f hImage hLocal K.
have[radius [hRadius [E [hImageE hTube]]]]:=
  @smooth_compact_interior_thickening R Y NY hNY n (@coordinate_basis R n)
    (@coordinate_basisP R n) Full hFull fK.
have hInterior:forall x,smooth_compact_carrier K x->
    norm_domain_interior NY (smooth_compact_carrier E) (f x).
  move=>x hx;exists radius;split;first exact:hRadius.
  move=>h hh;apply:(hTube (f x+h) (f x)).
  - change ((f @` smooth_compact_carrier K) (f x));by exists x.
  - rewrite [f x+h]addrC addrK;exact:ltW hh.
pose P:=fun i=>@current_compact_map_pushforward R h2 N n Z Full hZ hFull
  (g i) (current_smooth_approximation_image hG i)
  (current_smooth_approximation_class hG i) n S' hS'Compact.
have hQ:=@CurrentCompactLipschitzPushforward.laws R h2 N n n U Full hU hFull
  f hImage hLocal K T' hT'Flat.
have hFlatLimit:=@current_compact_lipschitz_image_chosen_approximation R h2
  N n n U Full hU hFull f hImage hLocal K T' hT'Flat Q hQ L Z g hApprox E
  hInterior.
have hWeak:=@current_flat_sequence_limit_weak R h2 n n Full hFull E P Q
  hFlatLimit.
have hImageZ:forall x,Z x->Full (f x) by [].
have hFZ:=@norm_class_zero_open_restriction R X Y NX NY U Z f hZU hZ hFClass.
have hWZ:=@norm_class_zero_open_restriction R X R^o NX
  (fun t:R^o=>`|t|) U Z wX hZU hZ hW.
have hBounds h
    (hH:positive_function_lattice
      (@compactly_supported_continuous_functions R VT) h):
    exists a:nat->R,
      (forall eps:R,0<eps->exists N:nat,forall i:nat,(N<=i)%N->
        `|a i-@radon_positive_compact_integral R VT targetWeight
          hTargetMeasure hTargetRadon h|<eps) /\
      forall i,forall phi:@current_test_space R h2 n Full hFull n,
        (forall y,@current_form_comass R h2 n n
          (@current_test_value R h2 n Full hFull n phi (set_val y))<=h y)->
        @current_value R h2 n Full hFull n (P i) phi<=a i.
  have hOriginal:=@current_continuous_pushforward_weight_compact_integral R
    h2 N n (k+n) U Full hU hFull T hT weight hWeightContinuous
    hWeightPositive f hImage hFClass hProper h hH.
  pose fZ:=@current_map_on_domain R N n Z Full f hImageZ.
  have hSmall:=(@current_neighbourhood_variation_total_integral_iff R h2 N
    (k+n) Z U hZ hU hZU T hT hSupportZ hSRepresented
    (fun x:UT=>h (fU x)*weight x) _).2 hOriginal.
  have hFunctions:
      (fun x:current_domain R N Z=>
        h (fU (@current_open_domain_inclusion R N Z U hZU x))*
          weight (@current_open_domain_inclusion R N Z U hZU x))=
      (fun x:current_domain R N Z=>h (fZ x)*wX (set_val x)).
    apply:funext=>x;congr (_*_);congr (h _);apply:val_inj;by [].
  rewrite hFunctions in hSmall.
  have[a [hA hLimit]]:=@map_slice_weighted_integral_limit R h2 N n (k+n)
    Z Full hZ S hSRepresented hSFinite KZ hSSupport f hImageZ hFZ wX hWZ
    g (current_smooth_approximation_image hG)
    (current_smooth_approximation_class hG)
    (current_smooth_approximation_uniform hG) h _ hH hSmall.
  exists a;split;first exact:hLimit.
  move=>i phi hPhi.
  pose hp:=@current_compact_map_proper R h2 N n n Z Full hZ S' (g i)
    (current_smooth_approximation_image hG i)
    (norm_class_continuous (current_smooth_approximation_class hG i 0%N))
    hS'Compact.
  pose gZ:=@current_map_on_domain R N n Z Full (g i)
    (current_smooth_approximation_image hG i).
  pose hY:=fun y:Y=>h (exist _ y (@mem_set _ Full y I):VT).
  have hIntegralU:is_measure_integral mu (real_total_integrand
      (fun x:UT=>hY (g i (set_val x))*wX (set_val x))) (a i)%:E.
    apply:((@current_neighbourhood_variation_total_integral_iff R h2 N
      (k+n) Z U hZ hU hZU T hT hSupportZ hSRepresented
      (fun x:UT=>hY (g i (set_val x))*wX (set_val x)) _).1).
    have hEq:(fun x:current_domain R N Z=>
        hY (g i (set_val (@current_open_domain_inclusion R N Z U hZU x)))*
          wX (set_val (@current_open_domain_inclusion R N Z U hZU x)))=
      (fun x:current_domain R N Z=>h (gZ x)*wX (set_val x)).
      apply:funext=>x;congr (_*_);congr (h _);apply:val_inj;by [].
    by rewrite hEq;exact:hA i.
  have hCap:forall x,@current_support R h2 N U hU (k+n) T x->
      @euclidean_operator_norm R N n
        (@current_map_differential R N n Z (g i) x)<=L.
    move=>x hx.
    exact:(current_compact_smooth_differential_bound hApprox i
      (hSupportZ x hx)).
  apply:(@map_slice_smooth_test_bound R h2 N n k U Z hU hZ hZU T hT KZ
    hSupport chi (g i) (current_smooth_approximation_class hG i)
    (current_smooth_approximation_image hG i) hp L hL0 hCap hY (a i) _
    hIntegralU phi).
  - by move=>y;rewrite /hY;exact:hH.2.
  - by move=>y;exact:(hPhi (exist _ y (@mem_set _ Full y I):VT)).
split.
- exact:(@current_weak_limit_compact_bounds_representable R h2 n n Full
    hFull P Q hWeak targetWeight hTargetMeasure hTargetRadon hBounds).
- move=>hRepresented.
  exact:(@current_weak_limit_compact_bounds_variation R h2 n n Full hFull
    P Q hWeak targetWeight hTargetMeasure hTargetRadon hBounds hRepresented).
Qed.
End MapSliceImageVariation.
