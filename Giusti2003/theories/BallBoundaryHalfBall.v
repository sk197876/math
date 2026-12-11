(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Restrict the spherical chart to a ball in the flat coordinates.
    Its upper half maps to the portion inside the original ball,
    and its flat face maps to the original sphere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology EuclideanCoordinateSplit EuclideanBallVolume.
From Giusti2003 Require Import BallBoundaryCharts.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfBall.
Variables (R : realType) (n : nat).
Local Notation E k := (inner_metric_space (@euclidean_inner_productP R k)).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation height := (@giusti_8_5_spherical_graph R n r).
Local Notation join := (@euclidean_join R n).

Lemma giusti_8_5_flat_half_ball_coordinates (z : E n) (t : R) :
  `|join (z,t)| < r/2 -> `|z| < r/2 /\ `|t| < r/2.
Proof.
move=> hzt.
have [hz ht] : `|z| <= `|join (z,t)| /\ `|t| <= `|join (z,t)|.
  split.
  - rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 // euclidean_join_norm.
    by rewrite lerDl sqr_ge0.
  rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 // euclidean_join_norm -normrX (ger0_norm (sqr_ge0 t)).
  by rewrite lerDr sqr_ge0.
exact: (conj (le_lt_trans hz hzt) (le_lt_trans ht hzt)).
Qed.

Theorem giusti_8_5_ball_boundary_chart_half_ball (z : E n) (t : R) :
  `|join (z,t)| < r/2 ->
  (`|chart (join (z,t))| < r) = (0 < t).
Proof.
move=> hzt.
have [hz ht] := giusti_8_5_flat_half_ball_coordinates hzt.
have hHalf : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have eqR : 2*(r/2) = r by rewrite mulrC divfK ?pnatr_eq0.
have eDouble : r/2+r/2 = r by rewrite -[RHS]eqR mulrDl !mul1r.
have hr2 : r/2 < r by rewrite -{2}eDouble ltrDl.
have hzr := lt_trans hz hr2.
have hHeight := @giusti_8_5_spherical_graph_positive R n r hr z hzr.
have hsq := @giusti_8_5_spherical_graph_square R n r hr z hzr.
have hzSq : `|z|^+2 < (r/2)^+2.
  by rewrite ltr_sqr ?nnegrE ?normr_ge0 ?ltW.
have hrr : (r/2)^+2 <= r^+2-(r/2)^+2.
  have he : r^+2-(r/2)^+2 = (r/2)^+2+2*(r/2)^+2.
    rewrite -{1}eqR.
    ring.
  by rewrite he lerDl mulr_ge0 ?ler0n ?sqr_ge0.
have hHeightHalf : r/2 < height z.
  rewrite -ltr_sqr ?nnegrE ?ltW // hsq.
  apply: le_lt_trans hrr _.
  by rewrite ltrD2l ltrN2.
have hUpper : t < 2*height z.
  apply: le_lt_trans (ler_norm t) _.
  apply: lt_le_trans (lt_trans ht hHeightHalf) _.
  by rewrite mulrDl !mul1r lerDl ltW.
by rewrite (@giusti_8_5_ball_boundary_chart_inside R n r hr z t hzr) hUpper andbT.
Qed.
End BoundaryHalfBall.
