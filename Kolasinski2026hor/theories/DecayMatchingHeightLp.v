(** Kolasiński, Lemma 9.22. The matching distance is square
    integrable on the closed good base. Restrict its bounded
    Lipschitz representative to that measured set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm CoveringFamilyUP
  MetricClosedBalls LipschitzUP NormMetricScaleContinuity RealMetricBackground RealNormUP NormMetric
  BorelFunctionBasic MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification BVCurveMeasurable
  BorelRegularMeasureUP BorelRegularFiniteRestriction MeasureStepIntegralIdentification MeasurableTotalBasic SummableRealFunctionUP TotalScalarLpUP
  ScalarApproximateTargetTopology.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import DecayMatchingHeightData DecayFiniteNonnegativeIntegrals HeightFiniteSquareLp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingHeightLp.
Variables (R : realType) (m l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation S := (real_line_metric R).
Local Notation NS := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (E : set (X m)) (f : X m -> menne_multiple_point_space (X l) Q) (v : X m -> X l) (s Lambda : R).
Local Notation h x := (menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation mu := (measure_restrict Leb E).

Theorem mk2_9_22_matching_height_ltwo :
  (0 < Q)%N -> 0 < s -> Lambda <= (Q%:R)^-1 ->
  E `<=` @metric_closed_ball R (X m) 0 (2*s) -> measure_measurable Leb E -> (Leb E < +oo)%E ->
  is_metric_lipschitz_bound E f Lambda -> is_metric_lipschitz_bound E v Lambda ->
  total_scalar_lp mu (2:R)%:E (fun x => h x).
Proof.
move=> Q0 s0 small inside measured finite lip_f lip_v.
have [K [B [B0 [bound [lips [agrees _]]]]]] := @mk2_9_22_matching_height_data R m l Q E f v v s Lambda
  Q0 s0 small inside lip_f lip_v.
have mu_measure := measure_restrict_is_measure LM E.
have mu_finite : (mu setT < +oo)%E by rewrite /measure_restrict setIT.
have positive x : 0 <= h x := mdist_ge0 (f x) (menne_repeated_point Q (v x)).
have K_cont : continuous (K : X m -> S).
  apply: (@metric_fixed_lipschitz_continuous R (X m) S _ 2 (ler0n R 2))=> x y.
  by rewrite real_line_metric_distanceE inner_metric_distanceE; exact: lips.
have regular : is_borel_regular_measure mu.
  exact: (@borel_regular_finite_measurable_restriction R (X m) Leb LM (@euclidean_lebesgue_borel_regular R m) E measured finite).
have K_measured := @borel_map_measure_measurable R (X m) S mu K mu_measure regular (continuous_borel_function K_cont).
have full := @measure_restrict_outside_null R (X m) Leb LM E (~` E) (fun _ hx => hx).
have same : measure_almost_equal mu (partial_function_total (K : X m -> S))
    (partial_function_total (fun x : X m => (h x : S))).
  apply: (measure_almost_everywhere_mono mu_measure _ full)=> x Ex.
  exists (K x); split; first reflexivity.
  exact: esym (agrees x Ex).
have h_measured := @measurable_function_almost_equal R (X m) S mu mu_measure _ _ K_measured same.
have continuous_square : continuous (fun z : S => (z^+2 : S)).
  have equal : (fun z : S => (z^+2 : S)) = fun z => z*z by apply: funext=> z; rewrite expr2.
  rewrite equal=> z; exact: cvgM (@cvg_id _ (nbhs z)) (@cvg_id _ (nbhs z)).
have square_measured := @measurable_total_borel_postcomposition R (X m) S S mu mu_measure _ _ h_measured
  (continuous_borel_function continuous_square).
have cap : measure_almost_everywhere mu [set x | (h x)^+2 <= B^+2].
  apply: (measure_almost_everywhere_mono mu_measure _ full)=> x Ex.
  apply: (@lerXn2r R 2 _ _ (positive x) B0).
  have value := bound x.
  by rewrite (agrees x Ex) (ger0_norm (positive x)) in value.
have [a [_ integral]] := @mk2_9_17_finite_nonnegative_integral R (X m) mu (fun x => (h x)^+2) (B^+2)
  mu_measure mu_finite (sqr_ge0 _) (@measurable_partial_real_embedding R (X m) mu mu_measure _ square_measured)
  (fun _ => sqr_ge0 _) cap.
have measured_NS : @is_measure_measurable_function R (X m) NS mu (partial_function_total (fun x => h x)).
  exact: (@measurable_total_borel_postcomposition R (X m) S NS mu mu_measure _ (fun z => z) h_measured
    (continuous_borel_function (@real_scalar_norm_identity_continuous R))).
exact: (@mk2_height_square_integral_lp R (X m) mu (fun x => h x) a mu_measure positive measured_NS integral).1.
Qed.

End DecayMatchingHeightLp.
