(** Menne (2010), proof of 3.2, p. 380.
    A compact subset of the limiting open ball
    lies in every sufficiently late moving ball.
    Intersecting with the fixed open cone preserves
    this containment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype sequences lra.
From Federer Require Import CompactMaximum MetricPairDistance MetricClosedBalls
  RealMetricBackground NormMetricScaleContinuity.
From Allard Require Import AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_moving_ball_compact_containment (R : realType) (X : metricType R)
    (center_j : nat -> X) (center : X) (r_j : nat -> R) (r : R)
    (C K : set X) :
  center_j @ \oo --> center -> (fun j => (r_j j : R^o)) @ \oo --> r ->
  compact K -> K `<=` [set x | mdist center x < r] `&` C ->
  \forall j \near \oo, K `<=` [set x | mdist (center_j j) x < r_j j] `&` C.
Proof.
move=> converges_center converges_r compact_K inside_K.
case: (pselect (K !=set0))=> nonempty_K.
- have continuity : continuous (fun x : X => (mdist center x : R^o)).
    apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R)
      (fun x => mdist center x) 1 ler01)=> u v.
    rewrite real_line_metric_distanceE mul1r.
    by have h := metric_pair_distance_change_bound center u center v; rewrite mdistxx add0r in h.
  have [x [hx maximal]] := @continuous_compact_maximum R X K
    (fun x => (mdist center x : R^o)) nonempty_K compact_K continuity.
  have x_lt : mdist center x < r := (inside_K x hx).1.
  pose e := (r-mdist center x)/3.
  have positive_e : 0 < e by rewrite /e divr_gt0 ?ltr0n // subr_gt0.
  have near_center : \forall j \near \oo, ball center e (center_j j).
    exact: (cvg_ballP _ _).1 converges_center e positive_e.
  have below_r : r-e < r by lra.
  have near_r := real_cvg_eventually_gt converges_r below_r.
  near=> j.
  have close_center : ball center e (center_j j) by near: j.
  have close_r : r-e < r_j j by near: j.
  move=> y hy; split; last exact: (inside_K y hy).2.
  have center_bound : mdist (center_j j) center < e.
    by rewrite metric_sym; move: close_center; rewrite ballEmdist.
  have triangle := metric_triangle (center_j j) center y.
  have max_y := maximal y hy.
  change (is_true (mdist (center_j j) y < r_j j)).
  rewrite /e in center_bound close_r; lra.
- have empty_K : K = set0.
    apply/seteqP; split=> x; last by [].
    by move=> hx; apply: nonempty_K; exists x.
  by rewrite empty_K; near=> j.
Unshelve. all: end_near.
Qed.
