(** Simon (1983), Section 7, p. 46, equation (7.6). When both the
    first variation and the tangent-field divergence have zero
    integral, the mean-curvature pairing has zero integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartMeanCurvatureIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (A : set X).

Theorem simon_7_6_zero_first_variation_mean_curvature
    (divergence tangent pairing : X -> R) :
  is_measure mu ->
  (forall z, A z -> divergence z = tangent z - pairing z) ->
  is_measure_subset_integral mu A (real_total_integrand divergence) 0%E ->
  is_measure_subset_integral mu A (real_total_integrand tangent) 0%E ->
  is_measure_subset_integral mu A (real_total_integrand pairing) 0%E.
Proof.
move=> is_mu split_at divergence_zero tangent_zero.
pose extension (f : X -> R) (z : X) := if `[< A z >] then f z else 0.
have on_A f z : A z -> extension f z = f z by move=> /asboolP Az; rewrite /extension Az.
have off_A f z : ~ A z -> extension f z = 0 by move=> /asboolPn Az; rewrite /extension (negPf Az).
have div_zero := (@real_subset_integral_total R X mu A divergence (extension divergence) 0%E
  (on_A divergence) (off_A divergence)).1 divergence_zero.
have tan_zero := (@real_subset_integral_total R X mu A tangent (extension tangent) 0%E
  (on_A tangent) (off_A tangent)).1 tangent_zero.
have difference := @real_total_integral_subtract R X mu is_mu (extension tangent)
  (extension divergence) 0 0 tan_zero div_zero.
rewrite subrr in difference.
apply: (@real_subset_integral_total R X mu A pairing
  (fun z => extension tangent z - extension divergence z) 0%E _ _).2 difference.
- by move=> z Az; rewrite !on_A // (split_at z Az) opprB addrC subrK.
- by move=> z Az; rewrite !off_A // subrr.
Qed.

End ChartMeanCurvatureIntegral.
