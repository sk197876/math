(** O'Neil (1963), Corollary 1.6, p. 134.
    The finite decreasing average on a positive tail has a measurable
    representative, obtained by keeping it constant below the tail. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra.
From Federer Require Import RealMetricBackground LipschitzIntervalRetraction LebesgueScalarMeasure
  CovariantMeasureOpenMeasurability
  RealNormUP NormMetric MeasureUP MeasurableFunctionUP TotalScalarLpUP TotalScalarMeasurability RationalSectionMeasurability.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPrimitive RearrangedAverageLipschitz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageMeasurable.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation avg := (@oneil_1_2_rearranged_average R X mu f).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).

Theorem oneil_1_6_rearranged_average_continuous_after_positive_endpoint (a : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < a -> (avg a < +oo)%E ->
  continuous (fun t : real_line_metric R => (fine (avg (Num.max a t)) : real_line_metric R)).
Proof.
move=> measure_mu levels a0 finite_a.
have [finite _] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels a0 finite_a.
move=> t U near.
have [eps eps0 inside] := (metricType_numDomainType.nbhs_mdistP (fine (avg (Num.max a t)) : real_line_metric R) U).1 near.
pose b := Num.max a t+1.
have a_floor : a <= Num.max a t by rewrite le_max lexx.
have floor_b : Num.max a t <= b by rewrite /b lerDl ler01.
have a_b := le_trans a_floor floor_b.
have finite_b : (avg b < +oo)%E by rewrite -(fineK (finite b (lt_le_trans a0 a_b))) ltry.
have [Lip _] := @oneil_1_6_rearranged_average_local_lipschitz R X mu f a b measure_mu levels a0 a_b finite_b.
pose K := fine (avg a)/a.
have nonnegative := le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f a)
  (@oneil_1_2_rearrangement_below_average R X mu f a a0).
have K0 : 0 <= K := divr_ge0 (fine_ge0 nonnegative) (ltW a0).
have K1 : 0 < K+1 by lra.
pose d := Num.min 1 (eps/(K+1)).
have d0 : 0 < d by rewrite /d lt_min ltr01 divr_gt0.
apply: (metricType_numDomainType.nbhs_mdistP t _).2.
exists d; first exact d0.
move=> u small; apply: inside.
change (is_true (`|t-u| < d)) in small.
move: small; rewrite /d lt_min=> /andP[one epsilon].
have shrink := @scalar_maximum_left_nonexpanding R a t u.
have ut : Num.max a u-Num.max a t < 1.
  have size := le_trans (ler_norm (Num.max a u-Num.max a t)) (ltac:(by rewrite distrC; exact: shrink)).
  exact: le_lt_trans size one.
have at_t : a <= Num.max a t <= b by apply/andP; split.
have at_u : a <= Num.max a u <= b.
  apply/andP; split; first by rewrite le_max lexx.
  have lt_upper : Num.max a u < b by move: ut; rewrite /b ltrBlDr addrC.
  exact: ltW lt_upper.
have estimate := Lip _ _ at_t at_u.
change (is_true (`|fine (avg (Num.max a t))-fine (avg (Num.max a u))| < eps)).
apply: le_lt_trans (le_trans estimate (@ler_wpM2l R K K0 _ _ shrink)) _.
move: epsilon; rewrite ltr_pdivlMr // => epsilon_scaled.
have compare : K*`|t-u| <= `|t-u|*(K+1).
  rewrite [leLHS]mulrC mulrDr mulr1 lerDl; exact: normr_ge0.
exact: le_lt_trans compare epsilon_scaled.
Qed.

Theorem oneil_1_6_rearranged_average_from_positive_endpoint (a : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < a -> (avg a < +oo)%E ->
  @is_measure_measurable_function R R [the topologicalType of scalar] L
    (total_scalar_function (fun t : R => fine (avg (Num.max a t)))).
Proof.
move=> measure_mu levels a0 finite_a.
have cont := @oneil_1_6_rearranged_average_continuous_after_positive_endpoint a measure_mu levels a0 finite_a.
exact (@real_total_scalar_measurable R R L LM _ (@lebesgue_continuous_total_measurable R _ cont)).
Qed.

Theorem oneil_1_6_rearranged_average_continuous_positive (a : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < a -> (avg a < +oo)%E ->
  forall t : R, 0 < t ->
    (fun u : real_line_metric R => (fine (avg u) : real_line_metric R)) @ (t : real_line_metric R) -->
      (fine (avg t) : real_line_metric R).
Proof.
move=> measure_mu levels a0 finite_a t t0.
have [finite _] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels a0 finite_a.
pose left := t/2.
have left0 : 0 < left by rewrite /left divr_gt0 ?ltr0n.
have left_lt : left < t by rewrite /left ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have finite_left : (avg left < +oo)%E by rewrite -(fineK (finite left left0)) ltry.
have cont := @oneil_1_6_rearranged_average_continuous_after_positive_endpoint left measure_mu levels left0 finite_left.
have open_left : open [set u : real_line_metric R | left < u].
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun u => u) left).
  by move=> u; exact: cvg_id.
have above : nbhs (t : real_line_metric R) [set u : real_line_metric R | left < u].
  by apply: open_nbhs_nbhs; split.
move=> U near.
have at_t : Num.max left t = t := max_idPr (ltW left_lt).
have A : nbhs (t : real_line_metric R) [set u : real_line_metric R | U (fine (avg (Num.max left u)))].
  by apply: (cont t); rewrite at_t.
apply: (filterS _ (filterI above A))=> u [upper belongs].
change (U (fine (avg (Num.max left u)))) in belongs.
by rewrite (max_idPr (ltW upper)) in belongs.
Qed.

End RearrangedAverageMeasurable.
