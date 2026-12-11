(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    For a ball, the upper hemisphere is a graph in the coordinates
    with the normal direction first. Reflection in this graph sends
    the adjacent inner collar to positive normal coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology EuclideanCoordinateSplit EuclideanBallVolume.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallChart.
Variables (R : realType) (n : nat).
Local Notation E k := (inner_metric_space (@euclidean_inner_productP R k)).
Variable radius : R.
Hypothesis hRadius : 0 < radius.

Definition giusti_8_5_spherical_graph (z : E n) := Num.sqrt (radius^+2 - `|z|^+2).
Local Notation height := giusti_8_5_spherical_graph.

Definition giusti_8_5_ball_boundary_chart (x : E n.+1) : E n.+1 :=
  let xy := @euclidean_split R n x in
  @euclidean_join R n (xy.1, height xy.1 - xy.2).

Lemma giusti_8_5_spherical_graph_positive z : `|z| < radius -> 0 < height z.
Proof.
move=> hz.
by rewrite /height sqrtr_gt0 subr_gt0 ltr_sqr ?nnegrE ?normr_ge0 ?ltW.
Qed.

Lemma giusti_8_5_spherical_graph_square z : `|z| < radius ->
  (height z)^+2 = radius^+2 - `|z|^+2.
Proof.
move=> hz; have ht := giusti_8_5_spherical_graph_positive hz.
move: ht; rewrite /height sqrtr_gt0=> hD.
by rewrite /height sqr_sqrtr ?ltW.
Qed.

Lemma giusti_8_5_ball_boundary_chart_join (z : E n) (t : R) :
  giusti_8_5_ball_boundary_chart (@euclidean_join R n (z,t)) =
  @euclidean_join R n (z, height z-t).
Proof. by rewrite /giusti_8_5_ball_boundary_chart euclidean_joinK. Qed.

Lemma giusti_8_5_ball_boundary_chart_involutive : involutive giusti_8_5_ball_boundary_chart.
Proof.
move=> x.
pose c := @euclidean_split R n x.
have e : @euclidean_join R n c = x := @euclidean_splitK R n x.
rewrite -e; clear e; case: c=> z t.
rewrite !giusti_8_5_ball_boundary_chart_join.
suff -> : height z-(height z-t) = t by [].
ring.
Qed.

Lemma giusti_8_5_ball_boundary_chart_face z : `|z| < radius ->
  `|giusti_8_5_ball_boundary_chart (@euclidean_join R n (z,0))| = radius.
Proof.
move=> hz.
apply/eqP; rewrite -(@eqrXn2 _ 2) ?nnegrE ?normr_ge0 ?ltW //.
rewrite giusti_8_5_ball_boundary_chart_join subr0 euclidean_join_norm
  (giusti_8_5_spherical_graph_square hz).
by rewrite addrCA subrr addr0.
Qed.

Theorem giusti_8_5_ball_boundary_chart_inside z t : `|z| < radius ->
  (`|giusti_8_5_ball_boundary_chart (@euclidean_join R n (z,t))| < radius) =
  ((0 < t) && (t < 2*height z)).
Proof.
move=> hz.
have hH := giusti_8_5_spherical_graph_positive hz.
have hHS := giusti_8_5_spherical_graph_square hz.
rewrite -ltr_sqr ?nnegrE ?normr_ge0 ?ltW // giusti_8_5_ball_boundary_chart_join euclidean_join_norm.
have e : `|z|^+2 + (height z-t)^+2 = radius^+2 - t*(2*height z-t).
  have e0 : (height z-t)^+2 = (height z)^+2 - t*(2*height z-t) by ring.
  rewrite e0 hHS.
  ring.
rewrite e.
have eLevel : (radius^+2 - t*(2*height z-t) < radius^+2) = (0 < t*(2*height z-t)).
  rewrite -[LHS]subr_gt0.
  have -> : radius^+2-(radius^+2-t*(2*height z-t)) = t*(2*height z-t) by ring.
  by [].
rewrite eLevel.
apply/idP/andP; last first.
- move=> [ht htH].
  by rewrite mulr_gt0 // subr_gt0.
move=> hp; split.
- case: (ltP 0 t)=> // ht.
  have hD : 0 <= 2*height z-t.
    rewrite subr_ge0; exact: le_trans ht (mulr_ge0 (@ler0n R 2) (ltW hH)).
  have hT : 0 <= -t by rewrite oppr_ge0.
  have h := mulr_ge0 hT hD.
  rewrite mulNr oppr_ge0 in h.
  by move: hp; rewrite ltNge h.
rewrite -subr_gt0.
case: (ltP 0 (2*height z-t))=> // hD.
have ht : 0 <= t.
  rewrite subr_le0 in hD.
  apply: le_trans _ hD.
  exact: mulr_ge0 (@ler0n R 2) (ltW hH).
have hD0 : 0 <= -(2*height z-t) by rewrite oppr_ge0.
have h := mulr_ge0 ht hD0.
rewrite mulrN oppr_ge0 in h.
by move: hp; rewrite ltNge h.
Qed.
End BallChart.
