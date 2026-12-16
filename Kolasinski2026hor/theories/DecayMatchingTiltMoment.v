(** Kolasiński, Lemma 9.22, equation (ip:tilt). Use the scalar
    part of 9.4 on the matching distance, then use the sheet
    varifold's domination by the cylinder restriction. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  HausdorffMeasure LipschitzUP BorelFunctionUP BorelFunctionBasic RealMetricBackground MeasureUP MeasureBasic MeasureSplit
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedIntegralIdentity
  MeasureIntegralUP MeasureIntegralGraphEquivalence CountablyMeasurableUP CountablyMeasurableBasic PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasurablePostcomposition MeasurableTotalBasic BVCurveMeasurable RadonBorelRegularity MeasureSubsetIntegral
  MeasureStepIntegralIdentification
  SummableRealFunctionUP SummableRealArithmetic RealPower RealPowerContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From MK2 Require Import ComparisonVarifoldMoment ComparisonDistributionIntegral DecayFiniteNonnegativeIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingTiltMoment.
Variables (R : realType) (m n Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Variables (A : set (X m)) (S : set (X n)) (p : X n -> X m) (t : X n -> GA).
Variables (k : X m -> R) (tilt : GB -> R) (V : set GB -> \bar R).
Local Notation W := (@set_varifold R n m S).
Local Notation mu := (measure_restrict Leb A).
Local Notation nu := (measure_restrict HK S).
Local Notation tangent := (@approximate_tangent_plane R n m nu).
Local Notation g := (fun z : X n => Num.sqrt (2*Q%:R)*tilt (z, t z)).
Local Notation level f d := [set x | d < f x].
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation tilt2 := (fun z : GB => (tilt z)^+2).

Theorem mk2_9_22_matching_tilt_moment (a b c : R) :
  (m <= n)%N -> (0 < Q)%N -> @is_locally_rectifiable_set R n m S ->
  is_metric_lipschitz_bound setT p 1 -> is_measure V -> (forall E, (W E <= V E)%E) ->
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  measure_countably_measurable W setT -> measure_countably_measurable V setT ->
  (forall z, 0 <= tilt z) -> (forall x, 0 <= k x) ->
  @is_borel_function GB (real_line_metric R) tilt2 ->
  measure_almost_everywhere nu [set z | partial_function_graph tangent z (t z)] ->
  (forall d, measure_measurable mu (level k d)) -> (forall d, measure_measurable nu (level g d)) ->
  (forall d, measure_measurable W (level tilt2 d) /\ measure_measurable V (level tilt2 d)) ->
  (forall d, 0 < d -> Leb ((A `&` level k d) `\` (p @` (S `&` level g d))) = 0%E) ->
  I mu (fun x => (k x)^+2) a -> I W tilt2 b -> I V tilt2 c -> a <= 2*Q%:R*c.
Proof.
move=> dim Q0 rect_S lips measure_V order count_mu count_nu count_W count_V
  tilt0 k0 borel_tilt correct measured_k measured_g measured_tilt inclusion I_A I_W I_V.
have power_k : (fun x : X m => real_power (k x) 2) = (fun x => (k x)^+2).
  by apply: funext=> x; exact: real_power_two (k0 x).
have power_tilt : (fun z : GB => real_power (tilt z) 2) = tilt2.
  by apply: funext=> z; exact: real_power_two (tilt0 z).
have base := @mk2_9_4_comparison_varifold_moment R m n Q A S p t k tilt 2 a b dim Q0
  (ltr0n R 2) rect_S lips count_mu count_nu tilt0 k0 (ltac:(by rewrite power_tilt))
  correct measured_k measured_g inclusion (ltac:(by rewrite power_k)) (ltac:(by rewrite power_tilt)).
have Qscale : (0:R) <= 2*Q%:R by rewrite mulr_ge0 ?ler0n.
rewrite divff ?pnatr_eq0 // (real_power_one_exponent Qscale) in base.
have measure_W := varifold_measure (@set_varifold_is_varifold R n m S rect_S).
have dominated := @mk2_9_4_integral_comparison_from_superlevels R GB GB W V tilt2 tilt2 b%:E c%:E
  measure_W measure_V count_W count_V (fun _ => sqr_ge0 _) (fun _ => sqr_ge0 _)
  (fun d => (measured_tilt d).1) (fun d => (measured_tilt d).2) I_W I_V (fun d _ => order _).
rewrite lee_fin in dominated.
exact: le_trans base (ler_wpM2l Qscale dominated).
Qed.

Theorem mk2_9_22_matching_tilt_integral_on_good_base (K M c : R) :
  (m <= n)%N -> (0 < Q)%N -> @is_locally_rectifiable_set R n m S ->
  is_metric_lipschitz_bound setT p 1 -> is_varifold V -> (V setT < +oo)%E ->
  (forall E, (W E <= V E)%E) -> measure_measurable Leb A -> (Leb A < +oo)%E ->
  0 <= K -> 0 <= M -> (forall x, 0 <= k x) -> (forall z, 0 <= tilt z) ->
  measure_almost_everywhere mu [set x | (k x)^+2 <= K] -> (forall z, (tilt z)^+2 <= M) ->
  is_measure_measurable_function mu (partial_function_total (k : X m -> real_line_metric R)) ->
  is_measure_measurable_function nu (partial_function_total (g : X n -> real_line_metric R)) ->
  @is_borel_function GB (real_line_metric R) tilt2 ->
  measure_almost_everywhere nu [set z | partial_function_graph tangent z (t z)] ->
  (forall d, 0 < d -> Leb ((A `&` level k d) `\` (p @` (S `&` level g d))) = 0%E) ->
  I V tilt2 c ->
  exists a, 0 <= a /\ is_measure_subset_integral Leb A (real_total_integrand (fun x => (k x)^+2)) a%:E /\
    a <= 2*Q%:R*c.
Proof.
move=> dim Q0 rect_S lips is_V finite_V order measured_A finite_A K0 M0 k0 tilt0 bound_k bound_tilt
  measurable_k measurable_g borel_tilt correct inclusion integral_V.
have LM := @euclidean_lebesgue_is_measure R m.
have is_W := @set_varifold_is_varifold R n m S rect_S.
have measure_W := varifold_measure is_W.
have measure_V := varifold_measure is_V.
have measure_mu := measure_restrict_is_measure LM A.
have measure_nu := measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) S.
have finite_mu : (mu setT < +oo)%E by rewrite /measure_restrict setIT.
have finite_W : (W setT < +oo)%E := le_lt_trans (order _) finite_V.
have finite_nu : (nu setT < +oo)%E.
  by rewrite -(@set_varifold_weight R n m S rect_S) varifold_weightE.
have count_mu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_mu) finite_mu.
have count_nu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_nu) finite_nu.
have count_W := finite_measurable_set_countably_measurable (measure_measurable_whole measure_W) finite_W.
have count_V := finite_measurable_set_countably_measurable (measure_measurable_whole measure_V) finite_V.
have continuous_square : continuous (fun z : real_line_metric R => (z^+2 : real_line_metric R)).
  have same : (fun z : real_line_metric R => (z^+2 : real_line_metric R)) = fun z => z*z.
    by apply: funext=> z; rewrite expr2.
  rewrite same=> z.
  exact: cvgM (@cvg_id _ (nbhs z)) (@cvg_id _ (nbhs z)).
have square_k := @measurable_total_borel_postcomposition R (X m) (real_line_metric R) (real_line_metric R)
  mu measure_mu _ (fun b => b^+2) measurable_k (continuous_borel_function continuous_square).
have square_W := @borel_map_measure_measurable R GB (real_line_metric R) W tilt2 measure_W
  (radon_borel_regular measure_W (varifold_radon is_W)) borel_tilt.
have square_V := @borel_map_measure_measurable R GB (real_line_metric R) V tilt2 measure_V
  (radon_borel_regular measure_V (varifold_radon is_V)) borel_tilt.
have [a [a0 integral_A]] := @mk2_9_17_finite_nonnegative_integral R (X m) mu (fun x => (k x)^+2) K
  measure_mu finite_mu K0 (@measurable_partial_real_embedding R (X m) mu measure_mu _ square_k)
  (fun _ => sqr_ge0 _) bound_k.
have [b [_ integral_W]] := @mk2_9_17_finite_nonnegative_integral R GB W tilt2 M
  measure_W finite_W M0 (@measurable_partial_real_embedding R GB W measure_W _ square_W) (fun _ => sqr_ge0 _)
  (measure_almost_everywhere_mono measure_W (fun z _ => bound_tilt z) (measure_almost_everywhere_true measure_W)).
exists a; split=> //; split.
- exact: ((@restricted_integral_zero_extension_iff R (X m) Leb LM A _ _ measured_A).1 integral_A).
apply: (@mk2_9_22_matching_tilt_moment a b c dim Q0 rect_S lips measure_V order count_mu count_nu count_W count_V
  tilt0 k0 borel_tilt correct _ _ _ inclusion integral_A integral_W integral_V).
- by move=> d; exact: (@mk2_9_17_measurable_real_superlevels R (X m) mu k d measurable_k).
- by move=> d; exact: (@mk2_9_17_measurable_real_superlevels R (X n) nu g d measurable_g).
by move=> d; split; [exact: (@mk2_9_17_measurable_real_superlevels R GB W tilt2 d square_W)|
  exact: (@mk2_9_17_measurable_real_superlevels R GB V tilt2 d square_V)].
Qed.

End DecayMatchingTiltMoment.
