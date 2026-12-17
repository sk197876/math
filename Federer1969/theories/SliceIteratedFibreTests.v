(** Federer (1969), 4.3.5, p. 442: the horizontal-limit identities
    on smooth tests give the closed-ball contraction in the second
    target, through its top-degree density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions RealMetricBackground
  LipschitzUP SmoothCompactSet SmoothTestSpaces CurrentSpaces CurrentPointEvaluation
  CurrentFlatNorm CurrentFlatDualSeminormBasic CurrentFlatFormSeminormLaws CurrentContraction
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardBasic
  FlatCurrentsUP FlatCurrentFinite FlatCurrentSmoothContraction
  MapSliceBallForm MapSliceImage MapSliceTopAction MapSliceCurrent
  MapSliceSmoothAgreement SliceRectifiableTestBaire MetricClosedBalls
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic SummableRealNormed
  TotalScalarMeasurability RealSubsetIntegralGraph TotalScalarCutoff
  SliceIteratedTopTests SliceIteratedFibreDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIteratedFibreTests.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation HN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (HN d)).
Local Notation Full := (fun _ : X v => True).
Local Notation hFull := (fun (x : X v) (_ : True) =>
  @norm_full_domain_interior R (X v) (Norm v) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable K : smooth_compact_set (HN N) U.
Variable g : X N -> X v.
Hypothesis hg : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M v] U g.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation S d := (@current_test_space R h2 N U hU d).
Local Notation test d := (@current_value R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation DT := (@current_test_space R h2 v Full hFull v).
Local Notation tv := (@current_test_value R h2 v Full hFull v).
Local Notation testV := (@current_value R h2 v Full hFull v).
Local Notation nu := (@euclidean_lebesgue_measure R v).
Local Notation hn := (euclidean_lebesgue_is_measure R v).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M v] y r).
Local Notation support := (@current_support R h2 v Full hFull v).
Local Notation subK := (smooth_compact_carrier K).
Local Notation GK := (@current_lipschitz_compact_image R N v U Full hU
  g (fun _ _ => Logic.I) hg K).
Local Notation Ctr T hT zeta :=
  (@map_slice_form_contraction R h2 N v k U hU g hg T hT zeta).
Local Notation coef := (@slice_iterated_top_form_coefficient R v).
Local Notation sign := ((-1 : R) ^+ (v * k)).

(** Source for [slice_iterated_fibre_ball_from_tests]: the
    contraction of the first slice in Federer 4.3.5, p. 443.
    Its Baire ball action and its smooth tests come from the same
    target density, as in 4.3.1, p. 435, with the printed sign. *)
Lemma slice_iterated_fibre_ball_from_tests (P : C (k + v))
    (hPK : FlatK (k + v) P) (hP : flat (k + v) P)
    (psi : S k) (u : X v -> R) (E : set DT) :
  is_measure_summable nu (real_total_integrand u) ->
  (forall z, ~(g @` subK) z -> u z = 0) ->
  (forall theta e, 0 < e -> exists chi, E chi /\
    @current_flat_test_seminorm R h2 v v Full hFull GK (theta - chi) < e) ->
  (forall theta, E theta -> is_measure_integral nu
    (real_total_integrand (fun z => coef (tv theta z) * u z))
    (test k (Ctr P hP (tv theta)) psi)%:E) ->
  forall z r, is_measure_subset_integral nu (B z r) (real_total_integrand u)
    (test k (Ctr P hP (map_slice_ball_form h2 z r)) psi)%:E.
Proof.
move=> hu hOff hDense hTest z r.
pose Q := @map_slice_image R h2 N v k U hU g hg P hP psi.
have hQ := @map_slice_image_flat R h2 N v k U hU g hg P hP psi.
have hQK : support Q `<=` smooth_compact_carrier GK.
  pose gamma := smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k) psi.
  pose P0 := @current_contraction R h2 N k v U hU gamma P.
  have hP0K := @flat_current_smooth_contraction_supported R h2 N k v U hU K gamma P hPK.
  pose hP0 := @map_slice_contraction_flat R h2 N v k U hU P psi hP.
  have hBound := @current_flat_lipschitz_pushforward_support R h2 N v v U Full hU hFull
    g (fun _ _ => Logic.I) hg P0 hP0.
  rewrite current_lipschitz_compact_image_carrier.
  move=> w hw.
  have [x hSx <-] := hBound w hw.
  exists x; last reflexivity.
  exact: (@flat_current_supported_support R h2 N v U hU K P0 hP0K x hSx).
pose s z0 := sign * u z0.
have [a ha] := hu.
have hs := @real_total_integral_scale R _ nu hn u a sign ha.
have hsMeas := total_scalar_real_measurable hn (real_integrand_measurable_scalar_norm hn hs.1).
have hsOff w : ~ smooth_compact_carrier GK w -> s w = 0.
  rewrite current_lipschitz_compact_image_carrier=> hw.
  by rewrite /s (hOff w hw) mulr0.
have hTestQ theta : E theta -> is_measure_integral nu
    (real_total_integrand (fun w => s w * coef (tv theta w))) (testV Q theta)%:E.
  move=> hTheta; have hT := hTest theta hTheta.
  have hThetaB := slice_rectifiable_test_form_baire theta.
  rewrite (map_slice_form_contraction_value hg hP hThetaB)
    federer_4_3_1_test_agreement in hT.
  have hScale := @real_total_integral_scale R _ nu hn _ _ sign hT.
  rewrite mulrA -expr2 sqrr_sign mul1r in hScale.
  apply: (measure_integral_graph_equivalent _ hScale)=> w b.
  by rewrite !real_total_integrand_graph /s -mulrA [u w * coef (tv theta w)]mulrC.
have hB := @slice_iterated_fibre_density R h2 v GK E Q s hQ hQK
  (ex_intro _ (sign * a) hs) hsMeas hsOff hDense hTestQ z r.
(* Federer 4.3.1, p. 435: the Baire action is the same signed target integral. *)
rewrite (map_slice_form_contraction_value hg hP (map_slice_ball_form_baire h2 z r)).
rewrite /map_slice_functional -/Q.
have hI0 := measure_integral_graph_equivalent (total_scalar_cutoff_integrand_graph _ _) hB.
have hScale := @real_total_integral_scale R _ nu hn _ _ sign hI0.
apply: (@real_subset_integral_total R _ nu _ u _ _ _ _).2 hScale.
  by move=> w hw; rewrite total_scalar_cutoff_on // /s mulrA -expr2 sqrr_sign mul1r.
by move=> w hw; rewrite total_scalar_cutoff_off // mulr0.
Qed.

End SliceIteratedFibreTests.
