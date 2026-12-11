(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Integrate a superlevel majorant and pass from its finite moment
    to the finite moment of the measurable output field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureDensityNullSets MeasureIntegralBounds MeasureIntegralGraphEquivalence MeasureIntegralComparison
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasurableFunctionUP
  MeasurableRealEmbedding LebesgueScalarMeasure CountablyMeasurableUP
  RealMetricBackground RealPower SummableRealFunctionUP ExtendedRealOrderTopology
  TotalNonnegativeProductIntegral.
From Giusti2003 Require Import MarcinkiewiczMeasurableCuts MarcinkiewiczDistributionIntegral
  MarcinkiewiczDistributionMeasurable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MomentComparison.
Variables (R : realType) (Y : choiceType).
Variable nu : set Y -> \bar R.
Hypothesis hNu : is_measure nu.
Variable a : Y -> real_line_metric R.
Hypotheses (ha : forall y, 0 <= a y)
  (hA : is_measure_measurable_function nu (partial_function_total a)).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).

Theorem giusti_marcinkiewicz_output_moment_bound (p B : R)
    (F : R -> extended_real_line R) :
  1 < p -> measure_countably_measurable nu setT ->
  (forall t, ((giusti_distribution_weight p t)%:E * nu [set y | (t < a y)%R] <= F t)%E) ->
  is_measure_integral Leb (partial_function_total F) B%:E ->
  exists b : R, 0 <= b /\ b <= B /\
    is_measure_integral nu (real_total_integrand (fun y => real_power (a y) p)) b%:E.
Proof.
move=> hp hCount hLe hF.
have hPower := giusti_marcinkiewicz_abs_real_power hNu p hA.
have e : (fun y => (real_power `|a y| p : real_line_metric R)) =
    (fun y => (real_power (a y) p : real_line_metric R)).
  by apply: funext=> y; rewrite ger0_norm.
rewrite e in hPower.
have hM := measurable_total_real_embedding hNu hPower.
pose G (y : Y) : extended_real_line R := (real_power (a y) p)%:E.
pose v := measure_lower_integral nu (partial_function_total G).
have hPos y : (0 <= G y)%E by rewrite /G lee_fin; exact: real_power_nonnegative.
have hInt := @total_nonnegative_integral_specification R Y nu hNu G hPos hM.
have hi : is_measure_integral nu (real_total_integrand (fun y => real_power (a y) p)) v.
  apply: (measure_integral_graph_equivalent _ hInt)=> y z.
  by rewrite real_total_integrand_graph.
have hDist := @giusti_2_12_distribution_power R Y nu hNu a hA p v hp ha hCount hi.
have hBound : (v <= B%:E)%E.
  apply: (measure_integral_monotone hLeb hDist hF).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> t _.
  by eexists; eexists; split; [reflexivity|split; [reflexivity|exact: hLe]].
have hNonneg : (0 <= v)%E.
  apply: (measure_integral_monotone hNu (measure_extended_zero_integral hNu) hInt).
  apply: (measure_almost_everywhere_mono hNu _ (measure_almost_everywhere_true hNu))=> y _.
  exists 0%E, (G y); split; [reflexivity|split; [reflexivity|exact: hPos]].
case eV : v hBound hNonneg hi=> [b| |] hBound hNonneg hi.
- exists b; rewrite -!lee_fin; by split.
- by move: hBound; rewrite leye_eq.
by move: hNonneg.
Qed.
End MomentComparison.
