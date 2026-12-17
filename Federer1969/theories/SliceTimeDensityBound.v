(** Federer (1969), 4.3.9 (3), p. 446: the mass estimate on
    ball quotients passes to the slices and then to their integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume MetricClosedBalls
  CurrentSpaces CurrentMassSealed MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureDerivationContext CenteredBallRelations DerivationIntegral
  MeasureDerivates AbsoluteContinuousPart MeasureUpperIntegralMonotone
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionBasic
  ExtendedRealOrderTopology
  PartialZeroExtension PartialExtendedOrderLoci MapSliceLimitExtension
  MapSliceExistence SlicePropertiesMass CurrentLipschitzLebesgueActionLebesguePoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeDensityBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R N)) U x.
Local Notation C := (@current_space R h2 N U hU k).
Local Notation D := (@current_test_space R h2 N U hU k).
Local Notation val := (@current_value R h2 N U hU k).
Local Notation M := (@CurrentMass.value R h2 N k U hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Vol r := (euclidean_unit_ball_volume R n * r^+n).
Local Notation Vr := (@centered_closed_ball_relation R [the metricType R of YT]).

(** Source for [slice_time_mass_upper_integral_from_quotients]:
    the positive-radius bound in Federer 4.3.9 (3), p. 446, passes
    through the weak slice limit by 4.1.7, p. 358, and then through
    the integral of the derivative by 2.9.7, pp. 155–156. This supporting
    implication applies to each of the two projected slice terms. *)
Lemma slice_time_mass_upper_integral_from_quotients
    (mu : set YT -> \bar R) (hMu : is_derivation_measure mu)
    (Z : YT -> C) (Q : YT -> R -> C) (E : set YT) :
  (mu setT < +oo)%E -> measure_measurable Leb E ->
  measure_almost_everywhere Leb [set y | forall psi : D,
    map_slice_radial_limit (fun r => val (Q y r) psi) (val (Z y) psi)] ->
  (forall y r, 0 < r -> (M (Q y r) <= (fine (mu (B y r)) / Vol r)%:E)%E) ->
  (measure_subset_upper_integral Leb E
    (partial_function_total (fun y : YT => M (Z y))) <= mu E)%E.
Proof.
move=> hFinite hE hConv hBall.
have hCtx := current_lipschitz_lebesgue_action_derivation_context R n.
have hMeasure := derivation_measure_law (derivation_context_measure hCtx).
(* Federer 2.9.5, p. 154, gives the finite radial derivative almost everywhere. *)
have hRadial := @map_slice_density_radial_limit R n mu hMu hFinite.
have hDensity : measure_almost_everywhere Leb [set y | exists t : R,
    partial_function_graph (measure_derivate mu Leb Vr) y t%:E /\
      (M (Z y) <= t%:E)%E].
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb hRadial hConv)).
  move=> y [[t [_ [hT hLimit]]] hTest].
  exists t; split=> //.
  (* The mass supremum of Federer 4.1.7, p. 358, passes to the radial limit. *)
  exact: (@slice_mass_radial_bound R h2 N k U hU (Q y) (Z y) _ t
    hTest (hBall y) hLimit).
(* Integrate the derivative on E by Federer 2.9.7, pp. 155–156. *)
have [_ hIntegral] := federer_2_9_7 hCtx hMu hE.
pose Der := measure_derivate mu Leb Vr.
pose DerE := partial_function_zero_extension (0 : extended_real_line R) E Der.
have hValue : measure_continuous_part mu Leb E = measure_upper_integral Leb DerE.
  exact: (measure_upper_integral_unique hIntegral.2.1
    (measure_upper_integral_specification Leb DerE)).
have hLe : measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_zero_extension (0 : extended_real_line R) E
      (partial_function_total (fun y : YT => M (Z y)))) DerE).
  apply: (measure_almost_everywhere_mono hLeb _ hDensity)=> y [t [hT hMass]].
  case: (pselect (E y))=> hy.
    exists (M (Z y)), t%:E; split.
      by apply/partial_function_zero_extension_on.
    split=> //; by apply/partial_function_zero_extension_on.
  exists 0%E, 0%E; split.
    by apply/partial_function_zero_extension_off.
  split; first by apply/partial_function_zero_extension_off.
  exact: lexx.
apply: (le_trans (measure_upper_integral_monotone hMeasure hLe)).
rewrite -hValue.
exact: (measure_continuous_part_le hMeasure (derivation_measure_borel_regular hMu)).
Qed.
End SliceTimeDensityBound.
