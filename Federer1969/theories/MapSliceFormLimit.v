(** Federer (1969), 4.3.1, p. 436: continuity of T restricted f^# phi
    in phi.  "If phi_j are Baire forms of degree n on R^n such that
    phi_j(y) -> phi(y) as j -> infinity whenever y in f(K),
    sup{||phi_j(y)|| : y in f(K) and j = 1, 2, 3, ...} < infinity, then
    F_K(T restricted f^# phi_j - T restricted f^# phi) -> 0 as
    j -> infinity."

    The forms phi_j and phi are bounded Baire forms, as required by the
    definition of T restricted f^# phi on p. 435.  The proof follows
    p. 436: T = (T - dS) + dS with M(T - dS) + M(S) = F_K(T), the
    estimate F_K(T restricted f^# phi) <= M[(T - dS) restricted f^#
    phi] + M(S restricted f^# phi) <= Lip(f|K)^n [||T - dS|| + ||S||]
    (||phi|| o f) applied to phi_j - phi, and the bounded convergence
    theorem (2.4.9, p. 85) for the finite measures ||T - dS|| and
    ||S||, which are carried by K. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassZeroTopology NormScalarClassZeroTopology NormOpenDomainLaws
  CurrentLipschitzCompactImage NormMetricContinuity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic OpenLocalLipschitzCompact SmoothCompactSet
  RealMetricBackground MetricSubsetBackground CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentDualNorm RealFunctionalNormUP PairingLinear
  CurrentMassSealed CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentCompactMapProper
  CurrentProperSupportDomain FlatCurrentsUP
  CurrentCompactLipschitzPushforwardUP CurrentCompactLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentContinuousPushforwardWeight ContinuousRadonDensity
  CurrentContraction FlatCurrentSmoothContraction SmoothTestSpaces
  CurrentTopFlatDensity CompactSummableMultivectors
  CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableAmbientFieldRepresentative
  CompactSummableFullCurrentAction CompactSummableFieldUP
  CompactSummableFieldSealed CompactSummableFieldLaws CurrentDensityVariation
  CurrentDensityNormMeasurable EuclideanOpenDomainMeasure
  EuclideanFullDomainMeasure EuclideanLebesgueDimensions
  ExtendedRealOrderTopology BaireFunctions BaireBorel TopologicalBorel
  BorelFunctionUP BorelFunctionBasic
  MeasureUP MeasureBasic MeasureDensity MeasurePushforward MeasureAlmostUP
  MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableGraphEquivalence MeasurableRealEmbedding SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialExtendedOrderLoci MeasureIntegralComparison
  RealFiniteDensityIntegral MeasureNonnegativeFiniteIntegral
  BorelDominatedNonnegativeIntegral CountablyMeasurableUP
  CountablyMeasurableFunctions CountablyMeasurableSubsets
  CurrentDomainRadonSigmaFinite RadonWeightedPushforwardIntegral
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDensityAction
  MapSliceTopAction
  MapSliceImage
  MapSliceVariation MapSliceMassBound MapSliceFlatBound MapSliceCurrent
  CurrentWeakSequenceLimit CurrentWeakCompactTestBounds CountableRadonDensity
  SmoothDomainCompactOpenCover NonnegativeDensitySetUpperBound
  RadonCompactScalarIntegral RealIntegralFunctionalUP CompactSupportFunctionUP
  FunctionLatticeUP RealFiniteDensityIntegral MeasureDensity
  MeasureIntegralComparison CurrentRadonSupport CurrentFiniteMassRepresentation
  RadonMeasureUP BorelFunctionBasic FiniteCoordinates CurrentEvaluation
  TensorUP Bilinear CurrentMassBasic CurrentMassRepresentation
  MeasureCharacteristicIntegral CharacteristicFunctionUP
  MeasureBoundedConvergence ExtendedRealOrderLimit PartialDominatedConvergence
  DominatedErrorGraphs PartialAbsolutePartsGraph PartialFunctionPostcomposition
  MeasureConullZeroIntegral FlatCurrentAttainedFlatFilling FlatCurrentBoundary
  CurrentTestExteriorDerivative SmoothFunctionSeminormFamily
  SmoothFunctionTopology
  SmoothDerivativeSeminormUP CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  CurrentBoundarySupport PartialExtendedOrderLoci CurrentBoundary MeasureSplit
  FlatCurrentFinite CurrentCompactSmoothApproximation
  BaireFunctions BairePairs BairePostcomposition MetricProductBackground
  AlternatingPairing PairingLinear SummableRealArithmetic
  MeasureIntegralUniqueness CompactSummableFieldUP CompactSummableFieldSealed
  CompactSummableFieldLaws EuclideanLebesgueDimensions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceFormDifference.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation AM:=(real_norm_metric_space hAN).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation value:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation C:=(@current_space R h2 n Full hFull n).

(** Source for [map_slice_form_negate_continuous]: v |-> -v is
    continuous for the comass norm, supporting "phi_j - phi" in
    Federer 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_form_negate_continuous:continuous (fun v:AM=>(-v:AM)).
Proof.
move=>a W hW.
have[e he hb]:=proj1 (metricType_numDomainType.nbhs_mdistP (-a:AM) W) hW.
apply:(proj2 (metricType_numDomainType.nbhs_mdistP a _)).
exists e=>// c hc;apply:hb.
change (AN (-a- -c)<e).
have hc':AN (a-c)<e by exact:hc.
by rewrite opprK addrC -opprB (real_seminorm_negate hAN.1).
Qed.

(** Source for [map_slice_bounded_baire_difference]: the difference of
    two bounded Baire forms is a bounded Baire form, Federer 2.2.15,
    p. 70, as used for "T restricted f^# phi_j - T restricted f^# phi"
    in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_bounded_baire_difference (phi chi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  is_map_slice_bounded_baire_form h2 chi->
  is_map_slice_bounded_baire_form h2 (fun y=>phi y-chi y).
Proof.
move=>[hP [B [hB0 hB]]] [hC [D [hD0 hD]]].
split;last first.
  exists (B+D);split;first exact:addr_ge0.
  move=>y;apply:(le_trans (real_seminorm_triangle hAN.1 _ _)).
  by rewrite (real_seminorm_negate hAN.1);exact:lerD.
have hNegB:=@baire_continuous_postcomposition R YT AM AM _
  map_slice_form_negate_continuous _ hC.
have hPair:=baire_pair_functions hP hNegB.
pose P:=[the metricType R of metric_product AM AM].
have hAdd:continuous (fun p:P=>(p.1+p.2:AM)).
  change (continuous (fun p:AM*AM=>(p.1+p.2:AM))).
  exact:real_norm_metric_add_continuous.
exact:(@baire_continuous_postcomposition R YT P AM _ hAdd _ hPair).
Qed.

(** Source for [map_slice_top_action_difference]: the number
    integral <xi, phi> dL^n is linear in phi, Federer 4.3.1, p. 435,
    as used for T restricted f^# phi_j - T restricted f^# phi on
    p. 436.  Supporting lemma. *)
Lemma map_slice_top_action_difference (Q:C) (phi chi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  is_map_slice_bounded_baire_form h2 chi->
  @is_flat_current R h2 n n Full hFull Q->
  map_slice_top_action Q (fun y=>phi y-chi y)=
    map_slice_top_action Q phi-map_slice_top_action Q chi.
Proof.
move=>hPhi hChi hQ.
have[g hg]:=map_slice_top_density_exists hQ.
have hD:=map_slice_bounded_baire_difference hPhi hChi.
have hI:=map_slice_top_action_integral hD hg.
have hIc:=real_total_integral_scale hLeb (-1)
  (map_slice_top_action_integral hChi hg).
have hAdd:=real_total_integral_add hLeb
  (map_slice_top_action_integral hPhi hg) hIc.
have hEq:(fun y=>pairing (value g y) (phi y)+
      -1*pairing (value g y) (chi y))=
    (fun y=>pairing (value g y) (phi y-chi y)).
  by apply:funext=>y;rewrite -!pairing_rightE linearB mulN1r.
rewrite hEq in hAdd.
by case:(measure_integral_unique hI hAdd)=>->;rewrite mulN1r.
Qed.
End MapSliceFormDifference.

Section MapSliceFormLimitFinite.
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
Local Notation fU:=(@current_map_on_domain R N n U Full f hImage).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation ZN:=(@current_form_comass R h2 N k).

(** Source for [map_slice_functional_difference]: [T restricted f^#
    (phi - chi)](psi) = [T restricted f^# phi](psi) - [T restricted f^#
    chi](psi), Federer 4.3.1, pp. 435–436.  Supporting lemma. *)
Lemma map_slice_functional_difference (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi chi:Y->A) (psi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  is_map_slice_bounded_baire_form h2 chi->
  Fn k T hT (fun y=>phi y-chi y) psi=Fn k T hT phi psi-Fn k T hT chi psi.
Proof.
move=>hPhi hChi.
rewrite /map_slice_functional (map_slice_top_action_difference hPhi hChi
  (@map_slice_image_flat R h2 N n k U hU f hLocal T hT psi)).
exact:mulrBr.
Qed.

(** Source for [map_slice_form_contraction_difference]:
    T restricted f^# phi - T restricted f^# chi = T restricted f^#
    (phi - chi), Federer 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_form_contraction_difference (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi chi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  is_map_slice_bounded_baire_form h2 chi->
  contraction T hT phi-contraction T hT chi=
    contraction T hT (fun y=>phi y-chi y).
Proof.
move=>hPhi hChi.
have hD:=map_slice_bounded_baire_difference hPhi hChi.
have hSum:contraction T hT (fun y=>phi y-chi y)+contraction T hT chi=
    contraction T hT phi.
  apply:(@current_values_extensional R h2 N k U hU)=>psi.
  rewrite (linD (hom_linear (@current_value R h2 N U hU k))) hom_addE.
  rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hT
    _ hD) (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hT
    _ hChi) (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hT
    _ hPhi).
  by rewrite map_slice_functional_difference// subrK.
by rewrite -hSum addrK.
Qed.

(** Source for [map_slice_form_comass_measurable]: x |-> ||rho(f(x))||
    is ||P|| measurable for a Baire form rho, Federer 4.3.1, p. 436,
    by 2.2.15, p. 70, and 2.3.2, p. 73.  Supporting lemma. *)
Lemma map_slice_form_comass_measurable (P:C (k+n))
    (hRep:@is_integration_representable_current R h2 N (k+n) U hU P)
    (rho:Y->A):
  is_map_slice_bounded_baire_form h2 rho->
  is_measure_measurable_function
    (@NormalisedCurrent.measure R h2 N (k+n) U hU P hRep)
    (real_total_integrand (fun x:UT=>AN (rho (f (set_val x))))).
Proof.
move=>hRho.
have hLaws:=@NormalisedCurrent.laws R h2 N (k+n) U hU P hRep.
have hBase:=normalised_distribution_representation_laws hLaws.
have hm:=distribution_representation_measure hBase.
have hr:=distribution_representation_radon hBase.
have hB:=borel_regular_borel_measurable hm (radon_borel_regular hm hr).
have hFClass:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  U f hU hLocal.
have hNormB:=continuous_borel_function
  (@real_norm_metric_norm_continuous R _ _ hAN).
have hValC:continuous (set_val:VT->YT) by exact:initial_continuous.
have hFUB:is_borel_function fU.
  exact:(continuous_borel_function
    (@current_map_on_domain_continuous R N n U Full f hImage hFClass)).
have hphiB:is_borel_function
    ((fun v:VT=>AN (rho (set_val v))):VT->real_line_metric R).
  exact:(borel_function_composition (borel_function_composition
    (continuous_borel_function hValC) (baire_function_borel hRho.1)) hNormB).
exact:(map_slice_borel_real_measurable hm hB
  (borel_function_composition hFUB hphiB)).
Qed.

(** Source for [map_slice_functional_sequence_limit]: for P in
    F_(m,K)(U) with M(P) < infinity and bounded Baire forms rho_j with
    rho_j(f(x)) -> 0 and ||rho_j(f(x))|| <= D for x in K,
    |[P restricted f^# rho_j](psi)| <= Lip(f|K)^n sup_K ||psi|| eps
    for all large j, uniformly in psi.  Federer 4.3.1, p. 436:
    M[P restricted f^# rho_j] <= Lip(f|K)^n ||P||(||rho_j|| o f) -> 0
    by the bounded convergence theorem, 2.4.9, p. 85.  Supporting
    lemma. *)
Lemma map_slice_functional_sequence_limit (K:smooth_compact_set hNX U)
    (L:R) (hLeast:@is_least_metric_lipschitz_constant R XT YT
      (smooth_compact_carrier K) f L)
    (P:C (k+n)) (hFlat:FlatK (k+n) K P) (hFinite:(M (k+n) P< +oo)%E)
    (hP:@is_flat_current R h2 N (k+n) U hU P) (rho:nat->Y->A) (D:R):
  (forall j,is_map_slice_bounded_baire_form h2 (rho j))->
  (forall j x,smooth_compact_carrier K x->AN (rho j (f x))<=D)->
  (forall x,smooth_compact_carrier K x->forall eps:R,0<eps->
    exists J:nat,forall j,(J<=j)%N->AN (rho j (f x))<eps)->
  forall eps:R,0<eps->exists J:nat,forall j,(J<=j)%N->forall psi:DT k,
    `|Fn k P hP (rho j) psi|<=L^+n*nu k K 0%N (inc k psi)*eps.
Proof.
move=>hRho hBound hConv eps hEps.
have hRep:=@current_finite_mass_representation R h2 N (k+n) U hU P hFinite.
pose mu:=@NormalisedCurrent.measure R h2 N (k+n) U hU P hRep.
have hLaws:=@NormalisedCurrent.laws R h2 N (k+n) U hU P hRep.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws hLaws).
have[massP [_ hMass]]:=@current_finite_mass_value R h2 N (k+n) U hU _
  hFinite.
have hTotal:mu setT=massP%:E.
  by rewrite /mu -(@current_represented_mass_total R h2 N (k+n) U hU P hRep).
have hChar:is_characteristic_function (@setT UT) (fun _:UT=>(1:R)).
  by constructor=>[x _ //|x hx];exfalso;exact:hx I.
have hOne:=@measure_characteristic_integral R UT mu hm setT
  (fun _=>1) hChar (measure_measurable_whole hm).
rewrite hTotal in hOne.
have hH:=@real_total_integral_scale R UT mu hm (fun _=>1) massP `|D| hOne.
have hSupport:=@flat_current_supported_support R h2 N (k+n) U hU K P hFlat.
have hAlmost:measure_almost_everywhere mu
    [set x:UT|@current_support R h2 N U hU (k+n) P (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N (k+n) U hU P hRep).
have hZ:is_measure_integral mu (real_total_integrand (fun _:UT=>(0:R))) 0.
  apply:(measure_almost_zero_integral hm).
  apply:(measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=>x _.
  exact/real_total_integrand_graph.
have hZM:=map_slice_borel_real_measurable hm
  (borel_regular_borel_measurable hm (radon_borel_regular hm
    (distribution_representation_radon
      (normalised_distribution_representation_laws hLaws))))
  (continuous_borel_function (@cst_continuous _ (real_line_metric R) 0)).
have hDom:forall j,measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value
      (real_total_integrand (fun x:UT=>AN (rho j (f (set_val x))))))
      (real_total_integrand (fun _:UT=>`|D|*1))).
  move=>j;apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x hx.
  have hK:=hSupport _ hx.
  have h0:0<=AN (rho j (f (set_val x))):=real_seminorm_nonnegative hAN.1 _.
  exists (AN (rho j (f (set_val x))))%:E,(`|D|*1)%:E;split.
    exists (AN (rho j (f (set_val x))))%:E.
    by split;[exact/real_total_integrand_graph|rewrite gee0_abs// lee_fin].
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin mulr1;apply:(le_trans (hBound j _ hK)).
  exact:ler_norm.
have hCvg:measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun j=>real_total_integrand (fun x:UT=>AN (rho j (f (set_val x)))))
    (real_total_integrand (fun _:UT=>(0:R)))).
  apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x hx.
  have hK:=hSupport _ hx.
  exists (fun j=>(AN (rho j (f (set_val x))))%:E),0%:E;split.
    by move=>j;exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  split.
    move=>c hc;exists 0%N=>j _;apply:(lt_le_trans hc);rewrite lee_fin.
    exact:(real_seminorm_nonnegative hAN.1 _).
  case=>[r hr|_|//].
  - rewrite lte_fin in hr;have[J hJ]:=hConv _ hK r hr.
    by exists J=>j hj;rewrite lte_fin;exact:hJ.
  - by exists 0%N=>j _;exact:ltry.
have hHS:is_measure_summable mu (real_total_integrand (fun _:UT=>`|D|*1)).
  by exists (`|D|*massP).
have[a [e [b [hA [hB [_ [_ hALimit]]]]]]]:=
  @measure_bounded_convergence R UT mu hm _ _ _ hHS
    (fun j=>map_slice_form_comass_measurable hRep (hRho j)) hZM hDom hCvg.
have hb:b=0 by have:=measure_integral_unique hB hZ;case.
have hLt:(b%:E<eps%:E)%E by rewrite hb lte_fin.
have[J hJ]:=hALimit.2 eps%:E hLt.
exists J=>j hj psi.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hc0:0<=L^+n*nu k K 0%N (inc k psi).
  apply:mulr_ge0;first exact:exprn_ge0.
  exact:(smooth_derivative_seminorm_nonnegative
    (smooth_function_derivative_seminorm_laws (hD k) K 0%N) (inc k psi)).
have[aD [hID hAD]]:=@map_slice_functional_variation R h2 N n k U hU f hLocal
  K P hRep hFlat hFinite psi L hLeast (rho j) (hRho j).
rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  P P hP (ex_intro _ K hFlat) (rho j) psi (erefl P)).
rewrite -lee_fin;apply:(le_trans hAD).
have hS:=@real_total_integral_scale R UT mu hm _ _
  (L^+n*nu k K 0%N (inc k psi)) (hA j).
apply:(le_trans (measure_integral_monotone hm hID hS _)).
  apply:(measure_almost_everywhere_mono hm _ hAlmost)=>x hx.
  exists (AN (rho j (f (set_val x)))*(L^+n*ZN
    (@current_test_value R h2 N U hU k psi (set_val x))))%:E,
    (L^+n*nu k K 0%N (inc k psi)*AN (rho j (f (set_val x))))%:E.
  split;first exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin mulrC;apply:ler_wpM2r.
    exact:(real_seminorm_nonnegative hAN.1 _).
  apply:ler_wpM2l;first exact:exprn_ge0.
  exact:(map_slice_test_value_bound psi (hSupport _ hx)).
rewrite lee_fin;apply:ler_wpM2l=>//.
by have:=hJ j hj;rewrite lte_fin;exact:ltW.
Qed.
End MapSliceFormLimitFinite.

Section MapSliceFormLimitEndpoint.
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
Local Notation fU:=(@current_map_on_domain R N n U Full f hImage).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation Fn d T hT:=
  (@map_slice_functional R h2 N n d U hU f hLocal T hT).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation ZN:=(@current_form_comass R h2 N k).

Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation dT:=(@current_test_exterior_derivative R h2 N k U hU).

(** Source for [federer_4_3_1_form_continuity]: "If phi_j are Baire
    forms of degree n on R^n such that phi_j(y) -> phi(y) as
    j -> infinity whenever y in f(K), sup{||phi_j(y)|| : y in f(K) and
    j = 1, 2, 3, ...} < infinity, then F_K(T restricted f^# phi_j -
    T restricted f^# phi) -> 0 as j -> infinity", Federer 4.3.1,
    p. 436.  Direct formalisation for T in F_(m,K)(U); the forms
    phi_j and phi are bounded Baire forms, as the definition of
    T restricted f^# phi on p. 435 requires, and the limit is stated
    in epsilon form. *)
Theorem federer_4_3_1_form_continuity (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hFlat:FlatK (k+n) K T)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phis:nat->Y->A) (phi:Y->A):
  (forall j,is_map_slice_bounded_baire_form h2 (phis j))->
  is_map_slice_bounded_baire_form h2 phi->
  (forall y,(f @` smooth_compact_carrier K) y->forall eps:R,0<eps->
    exists J:nat,forall j,(J<=j)%N->AN (phis j y-phi y)<eps)->
  (exists B:R,forall j y,(f @` smooth_compact_carrier K) y->
    AN (phis j y)<=B)->
  forall eps:R,0<eps->exists J:nat,forall j,(J<=j)%N->
    (@current_flat_norm R h2 N k U hU K
      (contraction T hT (phis j)-contraction T hT phi)<eps%:E)%E.
Proof.
move=>hPhis hPhi hConv [B hB] eps hEps.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
pose p:=L^+n.
have hp:0<=p by exact:exprn_ge0.
have hp1:0<p+1 by exact:ltr_wpDl.
pose e:=eps/4/(p+1).
have he:0<e by rewrite /e !divr_gt0.
have hpe:p*e<=eps/4.
  apply:(le_trans (_:p*e<=(p+1)*e)).
    by apply:ler_wpM2r;[exact:ltW|rewrite lerDl].
  by rewrite mulrC /e divfK// lt0r_neq0.
pose rho:=fun j y=>phis j y-phi y.
have hRho:forall j,is_map_slice_bounded_baire_form h2 (rho j).
  by move=>j;exact:map_slice_bounded_baire_difference.
have[Bp [_ hBp]]:=hPhi.2.
have hRhoB:forall j x,smooth_compact_carrier K x->AN (rho j (f x))<=B+Bp.
  move=>j x hx;apply:(le_trans (real_seminorm_triangle hAN.1 _ _)).
  rewrite (real_seminorm_negate hAN.1);apply:lerD;last exact:hBp.
  by apply:hB;exists x.
have hRhoC:forall x,smooth_compact_carrier K x->forall eps:R,0<eps->
    exists J:nat,forall j,(J<=j)%N->AN (rho j (f x))<eps.
  by move=>x hx;apply:hConv;exists x.
have[S [hSF [_ [hRF [hSfin hRfin]]]]]:=
  @flat_current_attained_flat_filling R h2 N (k+n) U hU K T hFlat.
have hBdF:=@flat_current_boundary_supported R h2 N (k+n) U hU K S hSF.
have hR:@is_flat_current R h2 N (k+n) U hU (T-bd (k+n) S):=ex_intro _ K hRF.
have hBd:@is_flat_current R h2 N (k+n) U hU (bd (k+n) S):=ex_intro _ K hBdF.
have hS:@is_flat_current R h2 N (k.+1+n) U hU S:=ex_intro _ K hSF.
have[J1 hJ1]:=@map_slice_functional_sequence_limit R h2 N n k U hU f hLocal
  K L hLeast _ hRF hRfin hR rho (B+Bp) hRho hRhoB hRhoC e he.
have[J2 hJ2]:=@map_slice_functional_sequence_limit R h2 N n k.+1 U hU f
  hLocal K L hLeast _ hSF hSfin hS rho (B+Bp) hRho hRhoB hRhoC e he.
exists (maxn J1 J2)=>j hj.
have hj1:(J1<=j)%N by apply:(leq_trans _ hj);rewrite leq_maxl.
have hj2:(J2<=j)%N by apply:(leq_trans _ hj);rewrite leq_maxr.
rewrite (@map_slice_form_contraction_difference R h2 N n k U hU f hLocal T hT
  _ _ (hPhis j) hPhi).
rewrite /current_flat_norm (@map_slice_form_contraction_hom R h2 N n k U hU
  f hLocal T hT _ (hRho j)).
apply:(@le_lt_trans _ _ (p*e*2)%:E).
  apply:(@current_flat_dual_upper_from_bound R h2 N k U hU K _ (p*e*2)).
    by rewrite mulr_ge0// mulr_ge0// ltW.
  move=>psi.
  have hSum:@is_flat_current R h2 N (k+n) U hU
      (1*:(T-bd (k+n) S)+bd (k+n) S).
    by rewrite scale1r subrK.
  change (`|Fn k T hT (rho j) psi|<=p*e*2*
    @current_flat_test_seminorm R h2 N k U hU K psi).
  rewrite (@map_slice_functional_current_independent R h2 N n k U hU f
    hLocal T (1*:(T-bd (k+n) S)+bd (k+n) S) hT hSum (rho j) psi);last first.
    by rewrite scale1r subrK.
  rewrite (@map_slice_functional_linear_current R h2 N n k U hU f hLocal
    1 _ _ hR hBd hSum (rho j) psi (hRho j)) mul1r.
  have hBoundary:=@map_slice_functional_boundary R h2 N n k U hU f hLocal S
    hS (rho j) psi.
  have hEq:Fn k (bd (k+n) S) hBd (rho j) psi=
      (-1)^+n*Fn k.+1 S hS (rho j) (dT psi).
    rewrite hBoundary mulrA -exprMn mulrNN mulr1 expr1n mul1r.
    exact:(@map_slice_functional_current_independent R h2 N n k U hU f
      hLocal _ _ hBd _ (rho j) psi (erefl _)).
  have hFirst:nu k K 0%N (inc k psi)<=
      @current_flat_test_seminorm R h2 N k U hU K psi.
    by rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula
      le_max lexx.
  have hSecond:nu k.+1 K 0%N (inc k.+1 (dT psi))<=
      @current_flat_test_seminorm R h2 N k U hU K psi.
    by rewrite current_test_exterior_derivative_inclusion
      /current_flat_test_seminorm current_flat_form_seminorm_formula le_max
      lexx orbT.
  have hSign:`|(-1)^+n*Fn k.+1 S hS (rho j) (dT psi)|=
      `|Fn k.+1 S hS (rho j) (dT psi)|.
    by rewrite normrM normrX normrN1 expr1n mul1r.
  rewrite hEq;apply:(le_trans (ler_normD _ _));rewrite hSign.
  rewrite -[p*e*2*_]mulrA mulr_natl mulr2n mulrDr.
  apply:lerD.
  - apply:(le_trans (hJ1 j hj1 psi)).
    rewrite -mulrA [_*e]mulrC mulrA;apply:ler_wpM2l=>//.
    by rewrite mulr_ge0// ltW.
  - apply:(le_trans (hJ2 j hj2 (dT psi))).
    rewrite -mulrA [_*e]mulrC mulrA;apply:ler_wpM2l=>//.
    by rewrite mulr_ge0// ltW.
rewrite lte_fin;apply:(le_lt_trans (_:p*e*2<=eps/4*2)).
  by apply:ler_wpM2r.
lra.
Qed.
End MapSliceFormLimitEndpoint.
