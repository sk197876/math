(** Menne (2012), proof of Lemma 5.7(7), p. 31.
    The balls with centre (1 - theta)x + theta c and radius
    theta r form an increasing family. The increase in the
    volume of the intersection with any set is bounded by the
    increase in the volume of the ball itself. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanClosedBallVolume
  EuclideanBallVolume TopologicalBorel MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureRestriction FiniteMeasureSetDifference.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedDefectBalls.
Variables (R : realType) (m : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variables (x c : X) (r : R).
Local Notation center t := (x + t *: (c-x)).

Definition menne_shifted_defect_ball t : set X :=
  metric_closed_ball (center t : X) (t*r).

Local Notation B := menne_shifted_defect_ball.
Hypothesis x_near : metric_closed_ball c r x.
Local Lemma x_near_norm : N (c-x) <= r.
Proof.
have hx : mdist c x <= r := x_near.
by rewrite inner_metric_distanceE -inner_norm_topologyE in hx.
Qed.

Lemma menne_shifted_ball_contains_x t :
  0 <= t -> B t x.
Proof.
move=> ht; change (mdist (center t : X) x <= t*r).
rewrite inner_metric_distanceE -inner_norm_topologyE.
change (N (center t - x) <= t*r).
have difference : center t - x = t *: (c-x).
  by rewrite addrAC subrr add0r.
rewrite difference inner_normZ ger0_norm //.
exact: (ler_wpM2l ht x_near_norm).
Qed.

Lemma menne_shifted_ball_nested s t :
  s <= t -> B s `<=` B t.
Proof.
move=> hst y hy.
have dist_c : mdist (center t : X) (center s : X) <= (t-s)*r.
  rewrite inner_metric_distanceE -inner_norm_topologyE.
  change (N (center t - center s) <= (t-s)*r).
  have difference : center t - center s = (t-s) *: (c-x).
    by rewrite opprD addrACA subrr add0r -scalerBl.
  rewrite difference inner_normZ ger0_norm ?subr_ge0 //.
  have diff_nonnegative : 0 <= t-s by rewrite subr_ge0.
  exact: (ler_wpM2l diff_nonnegative x_near_norm).
have tri := metric_triangle (center t : X) (center s : X) y.
have hy' : mdist (center s : X) y <= s*r := hy.
change (mdist (center t : X) y <= t*r).
apply: le_trans tri _.
have bound := lerD dist_c hy'; lra.
Qed.

Lemma menne_shifted_ball_within_base t :
  t <= 1 -> B t `<=` metric_closed_ball c r.
Proof.
move=> ht; have h := menne_shifted_ball_nested ht.
have end_ball : B 1 = metric_closed_ball c r.
  by rewrite /menne_shifted_defect_ball scale1r addrC subrK mul1r.
by rewrite end_ball in h.
Qed.

Theorem menne_shifted_ball_volume_increment (S : set X) s t :
  0 <= s -> s <= t ->
  0 <= fine (mu (S `&` B t)) - fine (mu (S `&` B s)) <=
    euclidean_unit_ball_volume R m * ((t*r)^+m - (s*r)^+m).
Proof.
move=> nonnegative_s st.
have nonnegative_t := le_trans nonnegative_s st.
have nonnegative_r : 0 <= r := le_trans (mdist_ge0 c x) x_near.
pose nu := measure_restrict mu S.
have hmu := euclidean_lebesgue_is_measure R m.
have hnu := measure_restrict_is_measure hmu S.
have restriction_bound A : (nu A <= mu A)%E.
  by apply: (@measure_mono R X mu hmu)=> y [_ hy].
have measurable_ball u : measure_measurable mu (B u).
  exact: (@euclidean_borel_measurable R m _
    (closed_borel_set (@metric_closed_ball_closed R X _ _))).
have normalize u : 0 <= u ->
    mu (B u) = (euclidean_unit_ball_volume R m * (u*r)^+m)%:E.
  move=> hu; exact: (@euclidean_closed_ball_normalized_volume R m
    (center u : X) (u*r) (mulr_ge0 hu nonnegative_r)).
have finite_nu u : 0 <= u -> nu (B u) \is a fin_num.
  move=> hu; rewrite (ge0_fin_numE (measure_nonnegative hnu _)).
  apply: le_lt_trans (restriction_bound (B u)) _.
  by rewrite normalize // ltry.
have ns := finite_nu s nonnegative_s.
have nt := finite_nu t nonnegative_t.
have nested := menne_shifted_ball_nested st.
apply/andP; split.
- rewrite subr_ge0 -lee_fin (fineK ns) (fineK nt).
  exact: (@measure_mono R X nu hnu (B s) (B t) nested).
- have volume_diff := @finite_measure_nested_difference R X mu hmu
    (B s) (B t) _ _ (measurable_ball s) nested
    (normalize s nonnegative_s) (normalize t nonnegative_t).
  have mass_diff := @finite_measure_nested_difference R X nu hnu
    (B s) (B t) _ _ (@measure_restrict_measurable R X mu S _ (measurable_ball s))
    nested (esym (fineK ns)) (esym (fineK nt)).
  have comp := restriction_bound (B t `\` B s).
  by move: comp; rewrite mass_diff volume_diff lee_fin mulrBr.
Qed.

End ShiftedDefectBalls.
