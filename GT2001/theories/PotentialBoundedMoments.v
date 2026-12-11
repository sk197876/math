(** Gilbarg and Trudinger (2001), (7.37) and (7.44), pp. 161 and 164.
    Bounded smooth tests and their gradient components have the
    finite moments required in the smooth Poincaré estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric LocalUniquenessExample RealMetricBackground
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableNormPower RealPower
  SummableRealFunctionUP SummableRealNormed
  RealTotalCharacteristicBounds MeasureNonnegativeIntegral
  TotalScalarLpUP BorelRegularMeasureUP BorelFunctionUP.
From GT2001 Require Import PotentialLpHolder.
From GT2001 Require Import PotentialRadialMeasurability PotentialFubiniBounds.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedMoments.
Variables (R : realType) (T : topologicalType).
Local Notation M := (real_line_metric R).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space GS).
Variable mu : set T -> \bar R.
Hypotheses (hMu : is_measure mu) (hReg : is_borel_regular_measure mu).
Variables (mass p : R).
Hypotheses (hMass : mu setT=mass%:E) (hp : 1 <= p).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem gt_7_44_borel_essentially_bounded_moment (f : T -> M) C :
  is_borel_function f -> measure_almost_everywhere mu [set x | `|f x| <= C] ->
  exists a : R, Int (fun x => real_power `|f x| p) a /\
    total_scalar_lp mu p%:E f.
Proof.
move=> hB hBound.
have hF := @real_integrand_measurable_scalar_norm R T mu hMu f
  (@gt_7_14_borel_integrand R T mu hMu hReg f hB).
have hP := @measurable_norm_positive_power R T R^o NS GS mu hMu p
  (partial_function_total (f : T -> ST)) (lt_le_trans (@ltr01 R) hp) hF.
have hPow : is_measure_measurable_function mu (real_total_integrand (fun x => real_power `|f x| p)).
  apply: (@measurable_function_graph_equivalent R T _ mu _ _ _ hP)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [w [hw hz]]; change (f x=w) in hw; by rewrite hw.
  by move=> hz; exists (f x).
have hDom : measure_almost_everywhere mu
    [set x | `|real_power `|f x| p| <= real_power C p].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hBound)=> x hx.
  change (`|real_power `|f x| p| <= real_power C p).
  rewrite ger0_norm ?real_power_nonnegative //.
  exact: real_power_monotone (normr_ge0 _) hx (lt_le_trans ltr01 hp).
have [a ha] := @gt_finite_real_integral_of_bound R T mu hMu _ _ _ hMass hPow hDom.
have hAE := @real_total_nonnegative_almost R T mu hMu (fun x => real_power `|f x| p)
  (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R T mu hMu _ hPow hAE.
have ha0 : 0 <= a by move: hI0; rewrite (measure_integral_unique hI ha) lee_fin.
have [hLp _] := @gt_scalar_lp_of_power R T mu hMu p f a hp ha0 hF ha.
by exists a.
Qed.
Theorem gt_7_44_borel_bounded_moment (f : T -> M) C :
  is_borel_function f -> (forall x, `|f x| <= C) -> 0 <= C ->
  exists a : R, Int (fun x => real_power `|f x| p) a /\
    total_scalar_lp mu p%:E f.
Proof.
move=> hB hBound _.
apply: (@gt_7_44_borel_essentially_bounded_moment f C hB).
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ (measure_almost_everywhere_true hMu)).
by move=> x _; apply: hBound.
Qed.
End BoundedMoments.
