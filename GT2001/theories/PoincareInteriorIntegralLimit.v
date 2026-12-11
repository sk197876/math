(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Interior exhaustion preserves the signed integrals defining the means. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP MeasureIntegralAbsolute MeasureSubsetIntegral MeasureBoundedConvergence
  SummableSubsetRestriction SummableRealFunctionUP ExtendedRealOrderTopology PartialZeroExtension PartialExtendedOrderLoci PartialDominatedConvergence
  PartialAbsolutePartsGraph PartialFunctionLimitExtremaUP ExtendedRealOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorIntegralLimit.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Variables (A : nat -> set T) (f : T -> R) (a : R).

Lemma gt_7_45_inner_integrals_converge :
  (forall n, measure_measurable mu (A n)) ->
  measure_almost_everywhere mu [set x | exists N, forall n, (N <= n)%N -> A n x] ->
  is_measure_integral mu (real_total_integrand f) a%:E ->
  exists b : nat -> R,
    (forall n, is_measure_subset_integral mu (A n) (real_total_integrand f) (b n)%:E) /\
    extended_order_limit (fun n => (b n)%:E) a%:E.
Proof.
move=> hA hCov hf.
pose F := real_total_integrand f.
pose H := partial_extended_function_absolute_value F.
pose v n := partial_function_zero_extension (0%E : extended_real_line R) (A n) F.
have hSum : is_measure_summable mu F by exists a.
have hH := @measure_summable_absolute_value R T mu hm F hSum.
have hv n : is_measure_measurable_function mu (v n).
  have [b hb] := @summable_measurable_zero_extension R T mu hm (A n) F (hA n) hSum.
  exact hb.1.
have hDom n : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (v n)) H).
  apply: (@measure_almost_everywhere_mono R T mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  exists (if pselect (A n x) then (`|(f x)%:E|)%E else 0%E), (`|(f x)%:E|)%E; split.
  - case: pselect=> hx.
    + exists (f x)%:E; split; last by [].
      apply/(partial_function_zero_extension_on _ _ _ hx); exact/real_total_integrand_graph.
    exists 0%E; split; last by rewrite abse0.
    by apply/(partial_function_zero_extension_off _ _ _ hx).
  split.
  - exists (f x)%:E; split; first exact/real_total_integrand_graph.
    reflexivity.
  by case: pselect=> hx; rewrite ?lexx ?abse_ge0.
have hLim : measure_almost_everywhere mu (partial_extended_convergence_locus v F).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hCov)=> x [N hx].
  pose value n := if pselect (A n x) then (f x)%:E else 0%E.
  exists value,(f x)%:E; split.
  - move=> n; rewrite /value; case: pselect=> hn.
    + apply/(partial_function_zero_extension_on _ _ _ hn); exact/real_total_integrand_graph.
    by apply/(partial_function_zero_extension_off _ _ _ hn).
  split; first exact/real_total_integrand_graph.
  split=> c hc; exists N=> n hn; have h := hx n hn; by rewrite /value; case: pselect.
have [b [e [c [hb [hc [_ [_ hLimit]]]]]]] := @measure_bounded_convergence R T mu hm v F H
  hH hv hf.1 hDom hLim.
have eC : c=a := EFin_inj (measure_integral_unique hc hf).
rewrite eC in hLimit.
by exists b.
Qed.
End InteriorIntegralLimit.
