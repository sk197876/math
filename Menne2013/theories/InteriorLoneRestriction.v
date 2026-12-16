(** Menne (2013), proof of Theorem 3.4, p. 724.
    Restriction to an interior comparison ball preserves
    the L1 moment and decreases its value. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction ExtendedRealOrderTopology MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableZeroExtension MeasurableGraphEquivalence
  RestrictedTotalLone TotalScalarCutoff SummableRealFunctionUP
  RadialHolderExtensionPolar VectorDaniellPairingMeasurability PartialFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma menne_3_4_nonnegative_moment_restrict (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (V W : set X) (F : X -> R) b :
  W `<=` V -> measure_measurable mu W -> (forall x, 0 <= F x) ->
  is_measure_integral (measure_restrict mu V) (real_total_integrand F) b%:E ->
  exists a : R, is_measure_integral (measure_restrict mu W) (real_total_integrand F) a%:E /\
    0 <= a <= b.
Proof.
move=> hSub hW hF hInt.
pose nu := measure_restrict mu V.
pose hn := measure_restrict_is_measure hm V.
have e : measure_restrict nu W = measure_restrict mu W.
  apply: funext=> S; rewrite /nu /measure_restrict.
  congr (mu _); apply/seteqP; split=> x; first by move=> [].
  by move=> [hx hS]; split; [exact: hSub|split].
have hMeas := @measure_restrict_measurable R X mu V W hW.
pose G := total_scalar_cutoff W F.
have hG0 := @measurable_zero_extension R X (extended_real_line R) nu hn 0%E W
  (real_total_integrand F) hMeas hInt.1.
have hG : is_measure_measurable_function nu (real_total_integrand G).
  exact: (@measurable_function_graph_equivalent R X _ nu _ _ (total_scalar_cutoff_integrand_graph W F) hG0).
have hDom x : `|G x| <= F x.
  case: (pselect (W x))=> hx.
  - by rewrite /G total_scalar_cutoff_on // ger0_norm.
  by rewrite /G total_scalar_cutoff_off // normr0.
have [a [ha hA]] := @real_total_dominated_integral R X nu hn G F b hG hInt hDom.
have hWInt := (@restricted_real_integral_cutoff_iff R X nu hn W F a%:E hMeas).2 ha.
rewrite e in hWInt.
exists a; split; first exact hWInt.
have h0 := @total_integral_nonnegative R X (measure_restrict mu W) _ _
  (measure_restrict_is_measure hm W) hF hWInt.
move: h0; rewrite lee_fin=> h0.
by rewrite h0 (le_trans (ler_norm a) hA).
Qed.
