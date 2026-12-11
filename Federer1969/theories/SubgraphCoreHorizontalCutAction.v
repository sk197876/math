(** Federer (1969), 4.5.9(5), p. 492. The compact scalar projection
    test integrates against the projected variation of the restricted
    positive horizontal contraction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormMetric HilbertFormCompactness AlternatingForms
    AlternatingPairing
  RealMetricBackground
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion
    CurrentZeroCovectorMaps
  CurrentMeasurableRestriction NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MultivectorDualSealed NormalTopSlab NormalTopSlabForm NormalTopStatement
  NormalTopIntegrable NormalTopCoefficient SubgraphCutoffScalarProjection
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP
  RestrictedIntegralIdentity RestrictedFunctionMeasurability
  RadonBorelRegularity ContinuousRealIntegrandMeasurable
  RadonWeightedPushforwardIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreHorizontalCutAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n+1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 (n+1) setT hU 0).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation tv := (@current_test_value R h2 (n+1) setT hU 0).
Local Notation UT := (current_domain R (n+1) setT).
Local Notation p := (@normal_top_projection R n).
Local Notation pU := (fun x : UT => p (set_val x)).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation ed := (@MultivectorDual.evaluation R X 0).
Local Notation zf := (@current_scalar_zero_form R (n+1)).
Local Notation cv := (@current_value R h2 (n+1) setT hU 0).

Variable Q : C.
Hypothesis hQ : @is_integration_representable_current R h2 (n+1) 0 setT hU Q.
Local Notation mu := (@NormalisedCurrent.measure R h2 (n+1) 0 setT hU Q hQ).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 (n+1) 0 setT hU
  Q hQ).
Local Notation sig x := (ed (xi x) (zf 1)).
Hypothesis hPositive : measure_almost_everywhere mu [set x : UT | sig x = 1].
Variable A : set UT.
Hypothesis hA : measure_measurable mu A.
Local Notation P := (@current_measurable_restriction R h2 (n+1) 0 setT hU Q hQ A
  hA).
Local Notation nu := (measure_restrict mu A).
Local Notation theta := (@subgraph_projection_scalar_test R h2 n).

(** Source for [subgraph_core_horizontal_cut_projected_integral]:
    the positive horizontal density makes the original restricted
    action depend only on the projected restricted variation, as
    used with the bounded ball in the proof of (5), p. 492. *)
Lemma subgraph_core_horizontal_cut_projected_integral (phi : DT) i :
  (forall x : UT, A x -> @normal_top_slab_cutoff R n i.+1 (set_val x) = 1) ->
  is_measure_integral (measure_pushforward pU nu) (real_total_integrand (coef
    phi))
    (cv P (theta phi i))%:E.
Proof.
move=> hPlateau.
have hN := @NormalisedCurrent.laws R h2 (n+1) 0 setT hU Q hQ.
have hLaw := normalised_distribution_representation_laws hN.
have hm := distribution_representation_measure hLaw.
have hr := distribution_representation_radon hLaw.
have hnu := measure_restrict_is_measure hm A.
have hOriginal := @current_measurable_restriction_action R h2 (n+1) 0
  setT hU Q hQ A hA (theta phi i).
pose f x := ed (xi x) (tv (theta phi i) (set_val x)).
pose g x := coef phi (pU x).
pose v := cv P (theta phi i).
have ePair : (fun x : UT => pairing (xi x) (tv (theta phi i) (set_val x))) = f.
  by apply: funext=> x; rewrite /f MultivectorDual.laws.
rewrite ePair in hOriginal.
have hF := (@restricted_integral_zero_extension_iff R UT mu hm A
  (real_total_integrand f) v%:E hA).2 hOriginal.
have hOn : measure_almost_everywhere nu [set x : UT | A x /\ sig x = 1].
  rewrite /measure_almost_everywhere /measure_restrict.
  apply: (@measure_null_subset R UT mu hm _ _ _ hPositive).
  move=> x [hAx hx] hSig.
  exact: hx (conj hAx hSig).
have hG : is_measure_integral nu (real_total_integrand g) v%:E.
  apply: (@measure_integral_almost_equal R UT nu hnu _ _ _ hF).
  apply: (measure_almost_everywhere_mono hnu _ hOn)=> x [hx hs].
  exists (g x)%:E; split; last exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  have hBeta := hPlateau x hx.
  rewrite /normal_top_slab_cutoff in hBeta.
  rewrite /f subgraph_projection_scalar_test_value hBeta mul1r.
  change (ed (xi x) (zf (g x)) = g x).
  have e : zf (g x) = g x *: zf 1.
    rewrite -linearZ; change (zf (g x) = zf (g x * 1)).
    by rewrite mulr1.
  rewrite e linearZ; change (g x * sig x = g x).
  by rewrite hs mulr1.
have hGCont : continuous (g : UT -> real_line_metric R).
  move=> x; exact: (continuous_comp (@normal_top_lower_continuous R n x)
    (@normal_top_coefficient_continuous R h2 n phi (pU x))).
have hM := @continuous_real_integrand_measurable R UT mu g
  hm (radon_borel_regular hm hr) hGCont.
have hMN := @measurable_function_for_restricted_measure R UT _ mu hm A
  (real_total_integrand g) hM.
exact: (@real_total_pushforward_integral_iff R UT Z nu hnu pU
  (coef phi) hMN v%:E).1 hG.
Qed.
End SubgraphCoreHorizontalCutAction.
