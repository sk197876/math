(** Federer (1969), 4.5.9 (8)–(10), pp. 488–489. A signed identity
    on projected tests gives the reverse inequality for the original
    variation measures. The sharp constant comes from the comass
    bound of the pulled-back test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  RealMetricBackground
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMassTestBound CurrentMultivectorDual
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentAmbientVariation CurrentIntegrationCriterion CurrentZeroCovectorMaps
  SmoothTestEvaluation NormalisedCurrentSealed MultivectorDualSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  DistributionVariationUP DistributionVariationBasic RealFunctionalNormUP
  ContinuousDualUP FunctionLatticeUP CompactSupportFunctionUP
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  RadonCompactScalarIntegral RadonPositiveCompactComparison
  RadonWeightedPushforwardIntegral CompactSupportSummability
  MeasureUP MeasurePushforward MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP VectorDaniellPairingMeasurability
  NormalTopSlab NormalTopSlabForm NormalTopStatement NormalTopFunctional
  NormalTopCoefficient NormalTopIntegrable NormalTopPullbackField
  NormalTopCylinderLimit NormalTopBoundaryValue
  SubgraphSmoothingBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphProjectedActionVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R Z NZ x).
Local Notation CB h k := (@current_space R h2 n setT h k).
Local Notation CX m := (@current_space R h2 (n + 1) setT hU m).
Local Notation D h k := (@current_test_space R h2 n setT h k).
Local Notation hE h k := (@current_smooth_space_laws R h2 n setT h k).
Local Notation cv h k := (@current_value R h2 n setT h k).
Local Notation tv h k := (@current_test_value R h2 n setT h k).
Local Notation AN k := (@current_form_comass R h2 n k).
Local Notation YN m := (@current_form_comass R h2 (n + 1) m).
Local Notation repB h k := (@is_integration_representable_current R h2 n
  k setT h).
Local Notation repX m := (@is_integration_representable_current R h2
  (n + 1) m setT hU).
Local Notation varB h k T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n k setT h T hT).
Local Notation varX m Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) m setT hU Q hQ).
Local Notation mB h k T hT :=
  (@current_open_ambient_variation_measure R h2 n k setT h T hT).
Local Notation p := (@normal_top_projection R n).
Local Notation pU := (fun x : UT => (p (set_val x) : EZ)).
Local Notation image := (@normal_top_image R n).
Local Notation var m := (@normal_top_variation R h2 n m).
Local Notation xi m := (@normal_top_density R h2 n m).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R EZ)).

(** Source for [subgraph_projected_base_compact_gauge]: the exact
    compact gauge of 4.1.5, p. 349, used to compare the base variation
    on Federer 4.5.9, p. 488. Transport the ambient gauge identity of
    4.1.18, p. 375, to the base whole-space presentation. *)
Local Lemma subgraph_projected_base_compact_gauge
    (h : forall x : Z, setT x -> norm_domain_interior NZ setT x)
    k (T : CB h k) (hT : repB h k T) (hr : is_radon_measure (varB h k T hT))
    (f : EZ -> R) : Kplus f ->
  is_distribution_variation_value (AN k) (smooth_test_values_hom (hE h k))
    (cv h k T) f (@radon_positive_compact_integral R EZ
      (varB h k T hT) (mB h k T hT) hr f)%:E.
Proof.
have eH : h = hFull by exact: Prop_irrelevance.
subst h; move=> hf.
pose b := @radon_positive_compact_integral R EZ
  (varB hFull k T hT) (mB hFull k T hT) hr f.
have hI := @radon_positive_compact_integral_laws R EZ
  (varB hFull k T hT) (mB hFull k T hT) hr f hf.
have hIntegral (a : R) :
  is_measure_integral (varB hFull k T hT) (real_total_integrand f) a%:E ->
  is_measure_integral (@current_ambient_variation R h2 n k T hT)
    (real_total_integrand f) a%:E.
  by rewrite current_open_ambient_variation_actual.
pose hmA := (@current_ambient_variation_laws R h2 n k T hT).1.
pose hrA := (@current_ambient_variation_laws R h2 n k T hT).2.
have hIA := @radon_positive_compact_integral_laws R EZ
  (@current_ambient_variation R h2 n k T hT) hmA hrA f hf.
have e := EFin_inj (measure_integral_unique (hIntegral b hI) hIA).
change (is_distribution_variation_value (AN k)
  (smooth_test_values_hom (hE hFull k)) (cv hFull k T) f b%:E).
rewrite e.
exact: (@current_ambient_variation_original_gauge R h2 n k T hT f hf).
Qed.

(** Source for [subgraph_projected_action_variation]: a base test
    action controlled by the absolute projected pairing integral
    gives the lower projected variation bound in Federer 4.5.9,
    (8)–(10), p. 488. Compare the exact compact gauges and use
    Radon regularity to extend the inequality to every set. *)
Theorem subgraph_projected_action_variation k m (Q : CX m)
    (hQ : repX m Q) (T : CB hV k) (hT : repB hV k T) :
  is_radon_measure (image (var m Q)) ->
  forall field : D hV k -> UT -> A_m X R^o m,
  (forall phi x, YN m (field phi x) <= AN k (tv hV k phi (pU x))) ->
  (forall phi, exists a : R, is_measure_integral (var m Q)
    (real_total_integrand (fun x => ed m (xi m Q x) (field phi x))) a%:E /\
    `|cv hV k T phi| <= `|a|) ->
  forall B : set EZ, (varB hV k T hT B <=
    measure_pushforward p (varX m Q hQ) B)%E.
Proof.
move=> hRadon field hField hAct.
pose mu := @NormalisedCurrent.measure R h2 (n + 1) m setT hU Q hQ.
pose vec := @NormalisedCurrent.auxiliary_density R h2 (n + 1) m setT hU Q hQ.
have hNorm := @NormalisedCurrent.laws R h2 (n + 1) m setT hU Q hQ.
have hBase := normalised_distribution_representation_laws hNorm.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose nu := measure_pushforward pU mu.
have hn := measure_pushforward_is_measure pU hm.
have hs : is_radon_measure nu.
  by move: hRadon; rewrite (normal_top_variation_represented hQ).
have hrT := @subgraph_base_variation_radon R h2 n k T hT.
pose F := @radon_positive_compact_integral R EZ nu hn hs.
pose G := @radon_positive_compact_integral R EZ (varB hV k T hT)
  (mB hV k T hT) hrT.
have hGt := @radon_positive_compact_integral_laws R EZ (varB hV k T hT)
  (mB hV k T hT) hrT.
have hFt := @radon_positive_compact_integral_laws R EZ nu hn hs.
move=> B; rewrite (@current_open_ambient_variation_actual R h2 (n + 1) m
  setT hU Q hQ).
change (varB hV k T hT B <= nu B)%E.
apply: (@radon_positive_compact_integral_comparison R EZ (varB hV k T hT)
  nu (mB hV k T hT) hn hrT hs G F hGt hFt) => f hf.
have hGauge := @subgraph_projected_base_compact_gauge hV k T hT hrT f hf.
have hp := @normal_top_lower_continuous R n.
have hfc : continuous (fun x : UT => (f (pU x) : real_line_metric R)).
  move=> x; exact: (continuous_comp (hp x) (hf.1.1 (pU x))).
have hMeas := @continuous_real_integrand_measurable R UT mu hm
  (fun A hA => borel_regular_borel_measurable hm (radon_borel_regular hm hr) hA)
  (fun x => f (pU x)) hfc.
have hI := (@real_total_pushforward_integral_iff R UT EZ mu hm pU f
  hMeas (F f)%:E).2 (hFt f hf).
have hTest phi : (forall y, AN k (tv hV k phi y) <= f y) ->
    cv hV k T phi <= F f.
  move=> hPhi.
  have [a [ha hA]] := hAct phi.
  rewrite (normal_top_variation_represented hQ)
    (normal_top_density_represented hQ) in ha.
  have hPoint x : `|ed m (vec x) (field phi x)| <= f (pU x).
    have hPair := real_functional_norm_bound
      (continuous_dual_norm_laws
        (@current_multivector_continuous_dual R h2 (n + 1) m) (vec x))
      (field phi x).
    apply: le_trans hPair _.
    have hUnit := normalised_distribution_density_unit_bound hNorm x.
    have hPos := real_seminorm_nonnegative
      (@current_form_comass_real_norm R h2 (n + 1) m).1 (field phi x).
    apply: le_trans (ler_wpM2r hPos hUnit) _; rewrite mul1r.
    exact: le_trans (hField phi x) (hPhi (pU x)).
  have [b [hb hB]] := real_total_dominated_integral hm ha.1 hI hPoint.
  have eA : a = b := EFin_inj (measure_integral_unique ha hb).
  rewrite -eA in hB.
  exact: le_trans (ler_norm _) (le_trans hA hB).
have hLe := distribution_variation_least_finite_bound hGauge hTest.
by rewrite lee_fin in hLe.
Qed.

(** Source for [subgraph_projected_pullback_action_variation]: for
    tests of the same degree, the pullback by p in Federer 4.5.8,
    p. 481, has comass at most that of the base test. This gives the
    reverse projected variation comparison of 4.5.9(10), p. 488. *)
Lemma subgraph_projected_pullback_action_variation k (Q : CX k)
    (hQ : repX k Q) (T : CB hV k) (hT : repB hV k T) :
  is_radon_measure (image (var k Q)) ->
  (forall phi, exists a : R, is_measure_integral (var k Q)
    (real_total_integrand (fun x => ed k (xi k Q x)
      (@normal_top_pullback_field R h2 n k phi x))) a%:E /\
      `|cv hV k T phi| <= `|a|) ->
  forall B : set EZ, (varB hV k T hT B <=
    measure_pushforward p (varX k Q hQ) B)%E.
Proof.
move=> hr hA.
apply: (@subgraph_projected_action_variation k k Q hQ T hT hr
  (@normal_top_pullback_field R h2 n k) _ hA).
exact: normal_top_pullback_field_bound.
Qed.

(** Source for [subgraph_projected_top_action_variation]: a signed
    identity on the coefficient of a top-degree base test determines
    the reverse bound of Federer 4.5.9(8) and (9), p. 488, using
    the 0-current extension of Federer 4.5.8, p. 481. *)
Lemma subgraph_projected_top_action_variation (Q : CX 0)
    (hQ : repX 0 Q) (T : CB hV n) (hT : repB hV n T) :
  is_radon_measure (image (var 0 Q)) ->
  (forall phi, `|cv hV n T phi| <=
    `|@normal_top_extension R h2 n Q
      (fun x : UT => @normal_top_coefficient R h2 n phi (pU x))|) ->
  forall B : set EZ, (varB hV n T hT B <=
    measure_pushforward p (varX 0 Q hQ) B)%E.
Proof.
move=> hr hAct.
pose field (phi : D hV n) (x : UT) := @current_scalar_zero_form R (n + 1)
  (@normal_top_coefficient R h2 n phi (pU x)).
apply: (@subgraph_projected_action_variation n 0 Q hQ T hT hr field).
  move=> phi x; rewrite /field current_zero_form_coefficient_norm
    current_scalar_zero_form_inverse.
  exact: normal_top_coefficient_bound.
move=> phi.
have [b [hb hbPhi]] := @current_test_positive_comass_bound R h2 n n setT hV phi.
have [a [ha _]] := @normal_top_pairing_integral R h2 n Q hQ hr phi b
  (ltW hb) (fun v => hbPhi (set_val v) (set_valP v)).
exists a; split; first exact: ha.
by rewrite -(normal_top_extension_value ha); exact: hAct.
Qed.

End SubgraphProjectedActionVariation.

Section SubgraphProjectedBoundaryActionVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation CB := (@current_space R h2 n setT hV d).
Local Notation CX := (@current_space R h2 (n + 1) setT hU d).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation repX := (@is_integration_representable_current R h2
  (n + 1) d setT hU).
Local Notation cv := (@current_value R h2 n setT hV d).
Local Notation p := (@normal_top_projection R n).
Local Notation var := (@normal_top_variation R h2 n d).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation varB T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV T hT).
Local Notation varX Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) d setT hU Q hQ).

(** Source for [subgraph_projected_boundary_action_variation]: a
    signed identity between a base boundary test and the projected
    action of the vertical contraction, as in Federer 4.5.9(10),
    p. 488, gives the reverse inequality for the original variation. *)
Lemma subgraph_projected_boundary_action_variation (Q : CX) (hQ : repX Q)
    (T : CB) (hT : repB T) :
  is_radon_measure (@normal_top_image R n (var Q)) ->
  (forall phi, `|cv T phi| <= `|@normal_top_form_value R h2 d Q (field phi)|) ->
  forall B : set EZ, (varB T hT B <= measure_pushforward p (varX Q hQ) B)%E.
Proof.
move=> hr hAct.
apply: (@subgraph_projected_pullback_action_variation R h2 n d Q hQ T hT hr)
  => phi.
have [b [_ hb]] := @normal_top_pullback_field_bounded R h2 d phi.
have [a [ha _]] := @normal_top_form_integral R h2 n d Q hQ hr (field phi)
  (@normal_top_pullback_support R h2 n d phi) b
  (@normal_top_pullback_support_compact R h2 n d phi)
  (@normal_top_pullback_field_continuous R h2 n d phi) hb
  (@normal_top_pullback_field_zero R h2 n d phi).
exists a; split; first exact: ha.
by rewrite -(normal_top_form_value_eq ha); exact: hAct.
Qed.

End SubgraphProjectedBoundaryActionVariation.
