(** Federer (1969), 4.3.1, p. 436: the estimate

      [T restricted f^# phi](psi) <= Lip(f|K)^n ||T||[(||phi|| o f) ||psi||]

    for T in F_(m,K)(U) with M(T) < infinity, psi in D^(m-n)(U) and a
    bounded Baire form phi of degree n on R^n.  Write
    f#(T restricted psi) = L^n wedge xi (4.1.18, p. 376).  By 4.1.7,
    p. 358, ||L^n wedge xi|| = L^n restricted ||xi||, hence

      |integral <xi, phi> dL^n| <= integral ||phi|| d||f#(T restricted psi)||.

    The measure inequality of MapSliceVariation.v and the integral
    formulas for images and densities (2.4.10, p. 85, and 2.4.18, p. 90)
    turn the right side into integral (||phi|| o f) Lip(f|K)^n ||psi||
    d||T||. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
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
  MapSliceVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceBorelMeasurable.
Variable R:realType.

(** Source for [map_slice_borel_total_measurable]: a Borel function is
    measurable for every measure for which the Borel sets are
    measurable, Federer 2.3.2, p. 73, as used for ||phi|| o f in
    4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_borel_total_measurable (X Y:topologicalType)
    (mu:set X->\bar R) (hm:is_measure mu)
    (hB:forall B,borel_set B->measure_measurable mu B) (u:X->Y):
  is_borel_function u->is_measure_measurable_function mu
    (partial_function_total u).
Proof.
move=>hu;constructor.
- rewrite partial_function_total_domain;exact:measure_almost_everywhere_true.
- move=>V hV;rewrite partial_function_total_preimage;apply:hB;exact:hu V hV.
Qed.

(** Source for [map_slice_borel_real_measurable]: the real form of
    [map_slice_borel_total_measurable], Federer 2.3.2, p. 73, used in
    4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_borel_real_measurable (X:topologicalType)
    (mu:set X->\bar R) (hm:is_measure mu)
    (hB:forall B,borel_set B->measure_measurable mu B) (u:X->R):
  is_borel_function (u:X->real_line_metric R)->
  is_measure_measurable_function mu (real_total_integrand u).
Proof.
move=>hu.
have hi:=measurable_total_real_embedding hm
  (map_slice_borel_total_measurable hm hB hu).
apply:(@measurable_function_graph_equivalent R X (extended_real_line R) mu _ _
  _ hi)=>x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [map_slice_real_nonnegative_locus]: a nonnegative real
    function is nonnegative almost everywhere, Federer 2.4.10, p. 85,
    as used in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_real_nonnegative_locus (X:choiceType) (mu:set X->\bar R)
    (hm:is_measure mu) (u:X->R):
  (forall x,0<=u x)->measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand u)).
Proof.
move=>hu;apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (u x)%:E;split;first exact/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [map_slice_real_finite_locus]: a real function is finite
    everywhere, Federer 2.4.2, p. 81, as used in 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_real_finite_locus (X:choiceType) (mu:set X->\bar R)
    (hm:is_measure mu) (u:X->R):
  measure_almost_everywhere mu
    (partial_extended_below_infinity_locus (real_total_integrand u)).
Proof.
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (u x)%:E;split;first exact/real_total_integrand_graph.
exact:ltry.
Qed.

(** Source for [map_slice_total_real_graph]: the real integrand and the
    extended total function have the same graph, Federer 2.4.2, p. 81.
    Supporting lemma. *)
Lemma map_slice_total_real_graph (X:Type) (u:X->R) x z:
  partial_function_graph (partial_function_total
    (fun x=>((u x)%:E:extended_real_line R))) x z <->
  partial_function_graph (real_total_integrand u) x z.
Proof. by rewrite real_total_integrand_graph. Qed.
(** Source for [map_slice_real_le_locus]: a pointwise inequality of
    real functions holds almost everywhere, Federer 2.4.3, p. 82, as
    used in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_real_le_locus (X:choiceType) (mu:set X->\bar R)
    (hm:is_measure mu) (u v:X->R):
  (forall x,u x<=v x)->measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand u)
      (real_total_integrand v)).
Proof.
move=>huv;apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _.
exists (u x)%:E,(v x)%:E;split;first exact/real_total_integrand_graph.
split;first exact/real_total_integrand_graph.
by rewrite lee_fin.
Qed.
End MapSliceBorelMeasurable.

Section MapSliceMassBound.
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
Local Notation UM:=(metric_subset (U:set XT)).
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
Local Notation QC:=(@CurrentCompactLipschitzPushforward.value R h2 N n n U
  Full hU hFull f hImage hLocal K T' hT'Flat).
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation mu:=(@NormalisedCurrent.measure R h2 N (k+n) U hU T hT).
Local Notation fU:=(@current_map_on_domain R N n U Full f hImage).
Local Notation wX:=(fun x:X=>(L^+n*@current_form_comass R h2 N k
  (@current_test_value R h2 N U hU k chi x):R^o)).
Local Notation weight:=(fun x:UT=>wX (set_val x)).
Local Notation lambda:=(measure_with_density mu (real_total_integrand weight)).
Local Notation targetWeight:=(measure_pushforward fU lambda).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation muF:=(@euclidean_open_domain_measure R n Full).
Local Notation hmF:=
  (proj1 (@euclidean_open_domain_measure_laws R n Full hFull)).
Local Notation hrF:=
  (proj2 (@euclidean_open_domain_measure_laws R n Full hFull)).
Local Notation xval:=(@compact_summable_multivector_value R h2 n n Full hFull).
Local Notation D:=(@compact_summable_multivector_current R h2 n n Full hFull).
Let hTF:@is_flat_current R h2 N (k+n) U hU T:=ex_intro _ K hFlat.

(** Source for [map_slice_functional_variation]: "If M(T) < infinity
    we see from 4.1.14 and 1.8.1, by approximation starting with the
    case when f and phi are of class infinity, that
    [T restricted f^# phi](psi) <= Lip(f|K)^n ||T||[(||phi|| o f)
    ||psi||]", Federer 4.3.1, p. 436.  Direct formalisation for a
    bounded Baire form phi; the integral exists in [0, infinity] and
    bounds the absolute value. *)
Theorem map_slice_functional_variation (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  exists a:(\bar R),is_measure_integral mu (real_total_integrand
      (fun x:UT=>AN (phi (f (set_val x)))*weight x)) a /\
    (`|@map_slice_functional R h2 N n k U hU f hLocal T hTF phi chi|%:E
      <=a)%E.
Proof.
move=>hPhi.
have hRep:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
have hBase:=normalised_distribution_representation_laws hRep.
have hmT:=distribution_representation_measure hBase.
have hrT:=distribution_representation_radon hBase.
have hBT:forall B,borel_set B->measure_measurable mu B.
  exact:(borel_regular_borel_measurable hmT (radon_borel_regular hmT hrT)).
have hBF:forall B,borel_set B->measure_measurable muF B.
  exact:(borel_regular_borel_measurable hmF (radon_borel_regular hmF hrF)).
(* the weight *)
have hFClass:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  U f hU hLocal.
have hCompact:=@flat_supported_current_compact R h2 N (k+n) U hU K T hFlat.
have hProper:=@current_compact_map_proper R h2 N n (k+n) U Full hU T f
  hImage hFClass hCompact.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hWeightContinuous:continuous weight.
  exact:(@norm_class_zero_scalar_restriction_continuous R X NX hNX U wX
    (@map_slice_weight_class_zero R h2 N n k U hU chi L)).
have hWeightPositive:forall x:UT,0<=weight x.
  move=>x;apply:mulr_ge0;first exact:exprn_ge0.
  exact:(real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N k).1 _).
have hWMeas:=@continuous_radon_density_measurable R UM mu hmT hrT weight
  hWeightContinuous.
have hWPos:=map_slice_real_nonnegative_locus hmT hWeightPositive.
have hLm:is_measure lambda:=measure_with_density_is_measure hmT hWPos.
have hBL:forall B,borel_set B->measure_measurable lambda B.
  by move=>B hB;apply:measure_with_density_measurable=>//;exact:hBT.
have hTm:=@current_continuous_pushforward_weight_measure R h2 N n
  (k+n) U Full hU T hT weight hWeightPositive f hImage.
have hTr:=@current_continuous_pushforward_weight_radon R h2 N n
  (k+n) U Full hU hFull T hT weight hWeightContinuous hWeightPositive f
  hImage hFClass hProper.
have hBTW:forall B,borel_set B->measure_measurable targetWeight B.
  exact:(borel_regular_borel_measurable hTm (radon_borel_regular hTm hTr)).
(* Borel functions *)
have hPhiB:=baire_function_borel hPhi.1.
have hNormB:=continuous_borel_function
  (@real_norm_metric_norm_continuous R _ _ hAN).
have hValC:continuous (set_val:VT->YT) by exact:initial_continuous.
have hValB:=continuous_borel_function hValC.
have hFUB:is_borel_function fU.
  exact:(continuous_borel_function
    (@current_map_on_domain_continuous R N n U Full f hImage hFClass)).
pose hphi:=fun v:VT=>AN (phi (set_val v)).
have hphiB:is_borel_function (hphi:VT->real_line_metric R).
  exact:(borel_function_composition (borel_function_composition hValB hPhiB)
    hNormB).
have hphiUB:is_borel_function
    ((fun x:UT=>hphi (fU x)):UT->real_line_metric R).
  exact:(borel_function_composition hFUB hphiB).
have hphiPos:forall v,0<=hphi v.
  by move=>v;exact:(real_seminorm_nonnegative hAN.1 _).
(* the integral over ||T|| *)
have hphiLM:=map_slice_borel_real_measurable hLm hBL hphiUB.
have hphiTM:=map_slice_borel_real_measurable hmT hBT hphiUB.
have[a1 hI1]:exists a1:(\bar R),is_measure_integral lambda
    (real_total_integrand (fun x=>hphi (fU x))) a1.
  have[h _]:=nonnegative_almost_finite_function_integral hLm hphiLM
    (map_slice_real_nonnegative_locus hLm (fun x=>hphiPos (fU x)))
    (map_slice_real_finite_locus hLm _).
  by eexists;exact:h.
have hIT:is_measure_integral mu (real_total_integrand
    (fun x:UT=>AN (phi (f (set_val x)))*weight x)) a1.
  exact:((@real_finite_density_integral_iff R UT mu lambda hmT weight
    (fun x=>hphi (fU x)) (measure_with_density_laws mu _) hWMeas hWPos
    hphiTM a1).1 hI1).
have hITW:is_measure_integral targetWeight (real_total_integrand hphi) a1.
  exact:((@real_total_pushforward_integral_iff R UT VT lambda hLm fU hphi
    hphiLM a1).1 hI1).
exists a1;split;first exact:hIT.
(* f#(T restricted psi) = L^n wedge xi *)
have hQFlat:=@map_slice_image_flat R h2 N n k U hU f hLocal T hTF chi.
have[xi hXi]:=(@current_top_flat_density R h2 n Full hFull _).1 hQFlat.
have hXi':@map_slice_image R h2 N n k U hU f hLocal T hTF chi=D xi.
  by rewrite hXi.
have hQC:@map_slice_image R h2 N n k U hU f hLocal T hTF chi=QC.
  exact:(@CurrentFlatLipschitzPushforward.compact_value R h2 N n n U Full hU
    hFull f hImage hLocal T' _ K hT'Flat).
have[_ hVar]:=@map_slice_image_variation R h2 N n k U hU f hLocal K T hT
  hFlat hFinite chi L hLeast.
have hRD:=@compact_summable_multivector_current_representable R h2 n n Full
  hFull xi.
pose VNx:=fun v:VT=>VN (xval xi v).
pose nu:=measure_with_density muF (real_total_integrand VNx).
have hMeasD:@NormalisedCurrent.measure R h2 n n Full hFull (D xi) hRD=nu.
  exact:(@current_open_density_variation R h2 n n Full hFull muF hmF hrF
    (xval xi) (@compact_summable_multivector_density_integrable R h2 n n
    Full hFull xi) hRD).
have hNuB:forall B,(nu B<=targetWeight B)%E.
  move=>B.
  have hE:QC=D xi by rewrite -hQC.
  move:hVar;rewrite hE=>hVar.
  by have:=hVar hRD B;rewrite hMeasD.
have hVNPos:=map_slice_real_nonnegative_locus hmF
  (fun v=>real_seminorm_nonnegative hVN.1 (xval xi v)).
have hNm:is_measure nu:=measure_with_density_is_measure hmF hVNPos.
have hBN:forall B,borel_set B->measure_measurable nu B.
  move=>B hB.
  exact:(@measure_with_density_measurable R VT muF hmF _ B hVNPos (hBF B hB)).
(* integral of ||phi|| for ||f#(T restricted psi)|| *)
pose F:=fun v:VT=>((hphi v)%:E:extended_real_line R).
have hITWF:is_measure_integral targetWeight (partial_function_total F) a1.
  apply:(measure_integral_graph_equivalent _ hITW)=>v z.
  exact:iff_sym (map_slice_total_real_graph hphi v z).
have hTSigma:=@current_domain_radon_countably_measurable R n Full hFull
  targetWeight hTm hTr.
have hClosed:closed [set y:real_line_metric R|y=0].
  change (closed [set (0:real_line_metric R)]).
  apply:accessible_closed_set1;apply:hausdorff_accessible.
  exact:metric_hausdorff.
have hNZ:=@measurable_function_nonzero_locus R VT (real_line_metric R)
  targetWeight hTm 0 (partial_function_total (hphi:VT->real_line_metric R))
  hClosed (map_slice_borel_total_measurable hTm hBTW hphiB).
rewrite /partial_function_nonzero_locus partial_function_total_preimage
  in hNZ.
have hLocus:measure_countably_measurable targetWeight [set v|F v<>0].
  apply:(measurable_subset_countably_measurable hTm _ (@subsetT _ _) hTSigma).
  have->:[set v|F v<>0]=(hphi:VT->real_line_metric R) @^-1` [set y|y<>0].
    apply/seteqP;split=>v /= hv.
    - by move=>h0;apply:hv;rewrite /F h0.
    - by move=>[h0];apply:hv.
  exact:hNZ.
have hFPos:forall v,(0<=F v)%E by move=>v;rewrite lee_fin.
have[b [hbI [hb0 hba]]]:=@borel_dominated_nonnegative_integral R VT
  targetWeight nu hTm hNm (radon_borel_regular hTm hTr) F a1 hBN hNuB hFPos
  hLocus hITWF.
have hbR:is_measure_integral nu (real_total_integrand hphi) b.
  apply:(measure_integral_graph_equivalent _ hbI)=>v z.
  exact:map_slice_total_real_graph.
have hphiFM:=map_slice_borel_real_measurable hmF hBF hphiB.
have hVNM:is_measure_measurable_function muF (real_total_integrand VNx).
  have hMeas:=@compact_summable_field_measurable R VT (exterior_power Y n)
    VN hVN muF hmF xi.
  exact:(@current_density_mass_measurable R h2 n n VT muF hmF (xval xi)
    (@current_density_weak_topology_measurable R h2 n n VT muF hmF
      (xval xi) hMeas.1)).
have hbF:=(@real_finite_density_integral_iff R VT muF nu hmF VNx hphi
  (measure_with_density_laws muF _) hVNM hVNPos hphiFM b).1 hbR.
(* the action as an integral over the full domain *)
have[g [hg _]]:=@compact_summable_ambient_field_representative R h2 n n xi.
have hDens:=@compact_summable_full_current_action R h2 n n xi.
rewrite -hg in hDens.
change (@is_current_density_action R h2 n n
  (@euclidean_lebesgue_measure R n) (@compact_summable_field_value R YT _ VN
  hVN _ (euclidean_lebesgue_is_measure R n) g) (D xi)) in hDens.
rewrite -hXi' in hDens.
have hAct:=map_slice_top_action_integral hPhi hDens.
rewrite hg in hAct.
have hActF:=@euclidean_full_domain_real_integral R n
  (fun y=>pairing (@compact_summable_multivector_ambient_value R h2 n n Full
    hFull xi y) (phi y)) _ hAct.
have hEq:(fun u:VT=>pairing (@compact_summable_multivector_ambient_value
    R h2 n n Full hFull xi (set_val u)) (phi (set_val u)))=
    (fun u=>pairing (xval xi u) (phi (set_val u))).
  apply:funext=>u.
  by rewrite (@compact_summable_multivector_ambient_inside R h2 n n Full hFull
    xi u).
rewrite hEq in hActF.
set c:=map_slice_top_action _ phi in hActF.
have hPair:forall u:VT,`|pairing (xval xi u) (phi (set_val u))|<=
    hphi u*VNx u.
  move=>u;rewrite mulrC.
  exact:(real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n n (xval xi u)) (phi (set_val u))).
have hUp:(c%:E<=b)%E.
  apply:(measure_integral_monotone hmF hActF hbF).
  apply:(map_slice_real_le_locus hmF)=>u.
  exact:le_trans (ler_norm _) (hPair u).
have hLow:((-1*c)%:E<=b)%E.
  apply:(measure_integral_monotone hmF
    (@real_total_integral_scale R VT muF hmF _ _ (-1) hActF) hbF).
  apply:(map_slice_real_le_locus hmF)=>u.
  rewrite mulN1r;apply:le_trans (ler_norm _) _.
  by rewrite normrN;exact:hPair.
rewrite /map_slice_functional normrM normrX normrN1 expr1n mul1r.
apply:le_trans _ hba.
have[hc|hc]:=leP 0 c.
- by rewrite ger0_norm.
- by rewrite ltr0_norm// -mulN1r.
Qed.
End MapSliceMassBound.
