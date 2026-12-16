(** Kolasiński, Lemma 10.7. Square the vertical height bound
    and integrate over the density carrier, using the
    comparison of its Hausdorff measure with the varifold
    weight on the same closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic BorelRegularMeasureUP TopologicalBorel
  BorelDominatedMeasureTransfer MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeIntegral MeasureUpperIntegralMonotone
  PartialExtendedOrderLoci ExtendedRealOrderTopology
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds.
From MK2 Require Import DecayHeightMeasureDomination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateHeightIntegral.
Variables (R : realType) (X : topologicalType) (mu nu : set X -> \bar R).
Variables (v d : X -> R) (L w : R).
Local Notation square u := (real_total_integrand (fun x => (u x)^+2)).

Theorem mk2_10_7_vertical_height_integral :
  is_measure mu -> is_measure nu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  (forall B, borel_set B -> measure_measurable nu B) -> (forall B, (nu B <= mu B)%E) ->
  0 <= L -> is_measure_measurable_function nu (square v) ->
  is_measure_integral mu (square d) w%:E ->
  measure_almost_everywhere mu [set x | 0 <= v x /\ v x <= (1+L)*d x] ->
  exists t : R, is_measure_integral nu (square v) t%:E /\ 0 <= t <= (1+L)^+2*w.
Proof.
move=> measure_mu measure_nu regular_mu finite_mu borel_nu dominated L0 measurable_v dist height.
pose majorant x := (1+L)^+2*(d x)^+2.
have integral_majorant := @real_total_integral_scale R X mu measure_mu (fun x => (d x)^+2) w ((1+L)^+2) dist.
have order : measure_almost_everywhere mu (partial_extended_le_locus (square v) (real_total_integrand majorant)).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ height)=> x [v0 vx].
  exists ((v x)^+2)%:E, (majorant x)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin /majorant -exprMn.
  exact: (@lerXn2r R 2 _ _ v0 (le_trans v0 vx) vx).
have from_height := @measure_upper_integral_monotone R X mu measure_mu _ _ order.
have comparison := @mk2_10_7_upper_integral_measure_domination R X mu nu (fun x => (v x)^+2)
  measure_mu measure_nu regular_mu finite_mu borel_nu dominated (fun x => sqr_ge0 (v x)).
have bound := le_trans comparison from_height.
rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) integral_majorant.2.1) in bound.
have positive := @real_total_nonnegative_almost R X nu measure_nu (fun x => (v x)^+2) (fun x => sqr_ge0 (v x)).
have [integral_value total0] := @nonnegative_measurable_function_integral R X nu measure_nu _ measurable_v positive.
have equal := measure_upper_integral_unique (measure_upper_integral_specification _ _) integral_value.2.1.
rewrite equal in bound.
have finite : measure_lower_integral nu (square v) \is a fin_num.
  rewrite (ge0_fin_numE total0); exact: le_lt_trans bound (ltry _).
pose t := fine (measure_lower_integral nu (square v)).
have tE : t%:E = measure_lower_integral nu (square v) := fineK finite.
exists t; split; first by rewrite tE.
apply/andP; split; rewrite -lee_fin tE.
- exact total0.
exact bound.
Qed.

End DecayApproximateHeightIntegral.
