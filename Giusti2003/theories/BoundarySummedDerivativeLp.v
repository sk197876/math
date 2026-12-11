(** Giusti (2003), section 10.2, equations (10.21)–(10.22).
    A squared coordinate of a weak derivative is dominated by
    the sum of the squared Hilbert lengths in (10.21). The integral
    bound therefore controls the actual L2 norm of that coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealPowerSuccessor RealPowerContinuity
  MeasureIntegralComparison VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryScalarPairingMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySummedDerivativeLp.
Variables (R : realType) (E : choiceType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation L f := (total_scalar_lp mu (2:R)%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu (2:R)%:E f).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_22_ltwo_of_dominating_moment (f g : E -> R) b :
  @is_measure_measurable_function R E (real_norm_metric_space (scalar_absolute_value_norm R))
    mu (total_scalar_function f) ->
  I g b -> (forall x, (f x)^+2 <= g x) ->
  L f /\ N f <= real_power b (2:R)^-1.
Proof.
move=> hf hG hDom.
have hFM := @giusti_10_3_square_of_measurable R E mu hm f hf.
have [a [hA hB]] := @real_total_dominated_integral R E mu hm _ _ _ hFM hG
  (fun x => ltac:(rewrite (ger0_norm (sqr_ge0 (f x))); exact: hDom x)).
have ha : 0 <= a.
  by move: (@total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (f x)) hA); rewrite lee_fin.
rewrite (ger0_norm ha) in hB.
have e : (fun x => real_power `|f x| 2) = fun x => (f x)^+2.
  apply: funext=> x; rewrite real_power_two ?normr_ge0 // -normrX.
  by rewrite ger0_norm ?sqr_ge0.
have [hL hN] := @gt_scalar_lp_of_power R E mu hm 2 f a (ler1n R 2) ha hf ltac:(by rewrite e).
split=> //; rewrite hN.
have hPos : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
exact: (@real_power_monotone R a b (2:R)^-1 ha hB hPos).
Qed.
End BoundarySummedDerivativeLp.
