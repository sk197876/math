(** Menne (2012), Lemma 7.8, p. 42.
    A uniform pointwise bound converts L1 error estimates into Lp
    estimates when approximating the adjoint gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric RealPower RealPowerSuccessor
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureNonnegativeIntegral
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableNormPower PartialNormPower
  RealTotalMeasurabilityProjection TotalScalarMeasurability TotalScalarLpUP
  VectorDaniellPairingMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointBoundedLpError.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem menne_7_8_bounded_lone_error_power (p M a : R) (g : X -> R) :
  1 < p -> (forall x, 0 <= g x <= M) -> Int g a ->
  exists b : R, Int (fun x => real_power (g x) p) b /\
    0 <= b <= real_power M (p-1) * a.
Proof.
move=> hp hB hg.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hP : 0 < p-1 by rewrite subr_gt0.
have hGreal := @real_total_measurability_projection R X mu hm g hg.1.
have hG := @real_total_scalar_measurable R X mu hm g hGreal.
have hPower := @measurable_norm_positive_power R X R^o NS GS mu hm p
  (total_scalar_function g) hp0 hG.
have hGpower : is_measure_measurable_function mu (real_total_integrand (fun x => real_power (g x) p)).
  apply: (measurable_function_graph_equivalent _ hPower)=> x z.
  have /andP [hx _] := hB x.
  rewrite /partial_norm_power real_total_integrand_graph /=.
  split.
  - move=> [a' [ha' hz]]; change (g x = a') in ha'.
    by rewrite -ha' (ger0_norm hx) in hz.
  - move=> hz; exists (g x); by rewrite (ger0_norm hx).
pose C := real_power M (p-1).
have hGdom := @real_total_integral_scale R X mu hm g a C hg.
have hPoint x : `|real_power (g x) p| <= C * g x.
  have /andP [hg0 hgM] := hB x.
  rewrite (ger0_norm (real_power_nonnegative _ _)).
  case: (eqVneq (g x) 0)=> [->|hx]; first by rewrite real_power_zero_base ?gt_eqF // mulr0.
  have hx0 : 0 < g x by rewrite lt_neqAle eq_sym hx hg0.
  have hE : p-1+1 = p by rewrite subrK.
  rewrite -{1}hE real_power_add_exponents_positive // real_power_one_exponent //.
  exact: (@ler_wpM2r R (g x) hg0 _ _ (real_power_monotone hg0 hgM hP)).
have [b [hb hUpper]] := @real_total_dominated_integral R X mu hm _ _ _ hGpower hGdom hPoint.
have hNN := @real_total_nonnegative_almost R X mu hm (fun x => real_power (g x) p)
  (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hb.1 hNN.
have hb0 : 0 <= b by move: hI0; rewrite (measure_integral_unique hI hb) lee_fin.
exists b; split=> //.
by apply/andP; split=> //; rewrite -(ger0_norm hb0).
Qed.
End AdjointBoundedLpError.
