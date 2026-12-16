(** O'Neil (1963), Definition 2.1 and Lemma 2.2, p. 136.
    The positive rearrangement has the same power integral as the
    absolute value of the original function, by equality of their
    superlevel measures. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import RealPower MeasureUP MeasureBasic CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedDistribution RearrangedAverage
  RearrangedPositiveDensity RearrangedPrimitive DistributionLayerIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedPowerIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Variable p : R.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation D := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation S := (@oneil_1_2_rearrangement R X mu f).
Local Notation F t := (fine (D t)).
Local Notation g x := (real_power `|f x| p).
Local Notation h t := (real_power (F t) p).
Local Notation root v := (real_power v p^-1).

Theorem oneil_2_2_equal_rearranged_power_integral (z : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) -> 0 < p ->
  (forall t, D t \is a fin_num) ->
  (is_measure_integral mu (real_total_integrand (fun x => g x)) z <->
   is_measure_integral L (real_total_integrand (fun t => h t)) z).
Proof.
move=> measure_mu count_mu levels p0 finite.
have F0 t : 0 <= F t.
  apply: fine_ge0; rewrite /oneil_1_5_positive_rearranged_density.
  by case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have g_level v (v0 : 0 <= v) : [set x | v < `|g x|] = [set x | root v < `|f x|].
  apply/seteqP; split=> x; rewrite /mkset (ger0_norm (real_power_nonnegative _ _)) !ltNge
    (real_power_le_root (normr_ge0 _) v0 p0)=> //.
have h_level v (v0 : 0 <= v) : [set t | v < `|h t|] =
    [set t | 0 < t /\ ((root v)%:E < S t)%E].
  apply/seteqP; split=> t.
  - rewrite /mkset (ger0_norm (real_power_nonnegative _ _)) ltNge (real_power_le_root (F0 t) v0 p0)=> high.
    have t0 : 0 < t.
      apply/negP=> nonpos; move: high.
      have no : ~~(0 < t) by apply/negP.
      by rewrite /oneil_1_5_positive_rearranged_density (negPf no) fine0 (real_power_nonnegative v p^-1).
    split=> //.
    have actual : (F t)%:E = S t by rewrite fineK // /oneil_1_5_positive_rearranged_density t0.
    have greater : root v < F t by rewrite ltNge.
    by rewrite -actual lte_fin; exact greater.
  move=> [t0 high]; rewrite /mkset (ger0_norm (real_power_nonnegative _ _)) ltNge (real_power_le_root (F0 t) v0 p0).
  have actual : (F t)%:E = S t by rewrite fineK // /oneil_1_5_positive_rearranged_density t0.
  have greater : root v < F t by move: high; rewrite -actual lte_fin.
  by move: greater; rewrite ltNge.
have measured_g v (v0 : 0 <= v) : measure_measurable mu [set x | v < `|g x|].
  by rewrite (g_level v v0); exact: levels.
have measured_h v (v0 : 0 <= v) : measure_measurable L [set t | v < `|h t|].
  rewrite (h_level v v0).
  exact: (@oneil_1_2_rearranged_superlevel_measurable R X mu f (root v) measure_mu levels (real_power_nonnegative _ _)).
have distribution v (v0 : 0 <= v) :
    oneil_1_2_distribution mu (fun x => g x) v = oneil_1_2_distribution L (fun t => h t) v.
  rewrite /oneil_1_2_distribution (g_level v v0) (h_level v v0).
  symmetry.
  exact: (@oneil_1_2_rearranged_distribution R X mu f (root v) measure_mu levels (real_power_nonnegative _ _)).
have input := @oneil_1_4_distribution_layer_integral R X mu (fun x => g x) z measure_mu count_mu measured_g.
have output := @oneil_1_4_distribution_layer_integral R R L (fun t => h t) z LM (lebesgue_scalar_countably_measurable R) measured_h.
have absolute_g : (fun x => `|g x|) = (fun x => g x).
  by apply: funext=> x; rewrite ger0_norm ?real_power_nonnegative.
have absolute_h : (fun t => `|h t|) = (fun t => h t).
  by apply: funext=> t; rewrite ger0_norm ?real_power_nonnegative.
rewrite absolute_g in input; rewrite absolute_h in output.
have equal : (fun v => if 0 < v then oneil_1_2_distribution mu (fun x => g x) v else 0%E) =
    (fun v => if 0 < v then oneil_1_2_distribution L (fun t => h t) v else 0%E).
  by apply: funext=> v; case: ifP=> // v0; exact: distribution v (ltW v0).
by rewrite equal in input; exact: iff_trans input (iff_sym output).
Qed.

End RearrangedPowerIntegral.
