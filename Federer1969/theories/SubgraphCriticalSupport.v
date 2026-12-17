(** Federer (1969), 4.5.15, p. 511. The support includes
    the centre and the boundary of the ball of radius k. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormClosureBalls CompactSupportFunctionUP
  EuclideanNormClosedBalls EuclideanBallGaussGeometry EuclideanNoncenteredVitali
  EuclideanLebesgueDimensions ApproximateDifferentialAffine MeasureUP MeasureAlmostBasic
  MetricClosedBalls SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalRadialHeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_critical_height_support]: the equality
    spt f = B(0,k) in Federer 4.5.15, p. 511. A small punctured
    ball has positive Lebesgue measure by 2.7.16, p. 135.
    The open ball has the closed ball as its closure by
    the ball closure used in 5.2.8(1), p. 544. *)
Theorem subgraph_critical_height_support (R : realType) n :
  let N := inner_norm (@euclidean_inner_productP R n.+1) in
  let E := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n.+1)) in
  @real_function_support R E (@subgraph_critical_height R n.+1) =
    metric_closed_ball (0 : E) (@subgraph_critical_log_radius R).
Proof.
move=> N E.
pose X := R_n R n.+1.
pose F := inner_metric_space (@euclidean_inner_productP R n.+1).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R n.+1).
pose f := @subgraph_critical_height R n.+1.
pose Leb := @euclidean_lebesgue_measure R n.+1.
pose hLeb := euclidean_lebesgue_is_measure R n.+1.
pose k := @subgraph_critical_log_radius R.
have hk : 0 < k := (andP (@subgraph_critical_log_radius_range R)).1.
pose A : set E := [set x | f x <> 0].
pose U : set E := [set x | N x < k].
pose C := metric_closed_ball (0 : E) k.
have hAC : A `<=` C.
  move=> x hx.
  rewrite /C euclidean_norm_closed_ballE /= subr0.
  rewrite leNgt; apply/negP=> hBad.
  apply: hx; apply: subgraph_critical_height_vanishes.
  exact: ltW hBad.
have hC : closed C := @metric_closed_ball_closed R E 0 k.
have hClAC := closureS hAC.
rewrite -(proj1 (closure_id C) hC) in hClAC.
have hZero : closure A (0 : E).
  apply: (proj2 (@norm_closure_balls R X N hN A 0))=> epsilon he.
  pose r := Num.min epsilon k / 2.
  have hr0 : 0 < Num.min epsilon k by rewrite lt_min he hk.
  have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
  have hsmall : r < Num.min epsilon k by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
  have hre : r < epsilon by move: hsmall; rewrite lt_min=> /andP h; exact h.1.
  have hrk : r < k by move: hsmall; rewrite lt_min=> /andP h; exact h.2.
  pose K := metric_closed_ball (0 : F) r.
  have hP : (0 < Leb K)%E := @euclidean_closed_ball_positive R n.+1 0 r hr.
  have [hW|hW] := pselect (exists y : X, K y /\ y <> 0).
  - have [y [hy hy0]] := hW.
    have hNy : N y <= r.
      by move: hy; rewrite /K /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
    have hY : 0 < N y.
      rewrite (@real_norm_positive R X N hN.1 hN.2); exact/eqP.
    have hBand : 0 < N y < k by rewrite hY (le_lt_trans hNy hrk).
    exists y; split.
    * rewrite /A /= /f /subgraph_critical_height hBand.
      move=> hyz; have hPos := @subgraph_critical_log_profile_positive R (N y) hBand.
      by rewrite hyz ltxx in hPos.
    * by rewrite subr0; exact: le_lt_trans hNy hre.
  - have hK0 : K `<=` [set (0 : F)].
      move=> y hy; have [hy0|hy0] := pselect (y=0); first exact hy0.
      by exfalso; apply: hW; exists y.
    have hNull := @measure_null_subset R F Leb hLeb K [set (0 : F)] hK0
      (@positive_euclidean_singleton_null R n 0).
    by rewrite hNull ltxx in hP.
have hU : U `<=` closure A.
  move=> x hx; have [hx0|hx0] := eqVneq x 0.
  - by rewrite hx0.
  - apply: subset_closure.
    have h0 : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
    have hBand : 0 < N x < k by rewrite h0 (hx : N x < k).
    rewrite /A /= /f /subgraph_critical_height hBand.
    move=> hxz; have hPos := @subgraph_critical_log_profile_positive R (N x) hBand.
    by rewrite hxz ltxx in hPos.
have hCU := closureS hU.
have hCA : closed (closure A) := @closed_closure E A.
rewrite /U (@euclidean_origin_ball_closure R n k hk)
  -(proj1 (closure_id (closure A)) hCA) in hCU.
apply/seteqP; split; [exact: hClAC|exact: hCU].
Qed.
