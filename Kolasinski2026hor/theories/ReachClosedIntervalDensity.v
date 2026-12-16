(** MK2, Corollary 3.17. Continuity extends an equality
    valid almost everywhere on the open parameter interval
    to the two endpoints as well as each interior point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground MetricOpenShrinking MetricClosedBalls
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma mk2_closed_interval_of_almost_everywhere (R : realType)
    (F : set (real_line_metric R)) :
  closed F ->
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) `]0,1[ F ->
  `[0,1] `<=` F.
Proof.
move=> hF hAE t /andP [ht0 ht1].
change (is_true (0<=(t:R))) in ht0.
change (is_true ((t:R)<=1)) in ht1.
apply: contrapT=> ht.
have [r [hr hBall]] := @metric_open_contains_closed_ball R
  [the metricType R of real_line_metric R] (~` F) t (closed_openC hF) ht.
pose a := Num.max 0 (t-r).
pose b := Num.min 1 (t+r).
have ha0 : 0<=a by rewrite /a le_max lexx.
have hat : t-r<=a by rewrite /a le_max lexx orbT.
have hb1 : b<=1 by rewrite /b ge_min lexx.
have hbt : b<=t+r by rewrite /b ge_min lexx orbT.
have hab : a<b.
  rewrite /a /b lt_min gt_max gt_max.
  have he1 : t-r<1.
    apply: lt_le_trans _ ht1.
    by rewrite ltrBlDr ltrDl.
  have he2 : 0<t+r.
    apply: le_lt_trans ht0 _.
    by rewrite ltrDl.
  have he3 : t-r<t+r by rewrite ltrBlDr -addrA ltrDl; exact (addr_gt0 hr hr).
  by rewrite ltr01 he1 he2 he3.
have hSub : `]a,b[ `<=` ( `]0,1[ `\` F : set (real_line_metric R)).
  move=> s /andP [has hsb]; split.
  - apply/andP; split; [exact: le_lt_trans ha0 has | exact: lt_le_trans hsb hb1].
  - apply: hBall.
    change (is_true (`|t-s|<=r)); rewrite ler_norml.
    have he1 := le_lt_trans hat has.
    have he2 := lt_le_trans hsb hbt.
    apply/andP; split; lra.
have hNull := @measure_null_subset R (real_line_metric R) (@lebesgue_scalar_measure R)
  (@lebesgue_scalar_is_measure R) _ _ hSub hAE.
rewrite lebesgue_scalar_open_interval // in hNull; last exact: ltW hab.
have hPos : (0 < (b-a)%:E)%E by rewrite lte_fin subr_gt0.
by rewrite hNull ltxx in hPos.
Qed.

Lemma mk2_closed_interval_of_open_interval (R : realType)
    (F : set (real_line_metric R)) :
  closed F -> `]0,1[ `<=` F -> `[0,1] `<=` F.
Proof.
move=> hC hSub.
apply: mk2_closed_interval_of_almost_everywhere hC _.
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _
  (measure_almost_everywhere_true (lebesgue_scalar_is_measure R))).
by move=> t _; exact: hSub.
Qed.
