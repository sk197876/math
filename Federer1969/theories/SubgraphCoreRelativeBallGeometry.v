(** Federer (1969), 4.5.3, p. 476. At each point of the original
    open ball, a ball of radius d fits in its intersection with
    the ball of radius 2d centered at that point. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology RealNormUP HilbertFormCompactness
  NormMetric MetricClosedBalls EuclideanBallVolume EuclideanLebesgueDimensions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreRelativeBallGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XL := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation B a r := ([set x : XT | NX (x-a) < r]).

(** Source for [subgraph_core_norm_ball_open]: the real-norm
    presentation of the open ball in Federer 4.5.3, p. 476. *)
Lemma subgraph_core_norm_ball_open (a : X) r : open (B a r).
Proof.
have -> : B a r = [set x : XT | @mdist R XT a x < r].
  apply/seteqP; split=> x.
  - change (NX (x-a) < r -> NX (a-x) < r).
    by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
  change (NX (a-x) < r -> NX (x-a) < r).
  by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
exact: metric_open_ball_open.
Qed.

(** Source for [subgraph_core_norm_ball_volume]: the exact
    Lebesgue volume of the original ball, Federer 2.7.16, p. 135. *)
Lemma subgraph_core_norm_ball_volume (a : X) r : 0 < r ->
  L (B a r) = ((euclidean_unit_ball_volume R n) * r^+n)%:E.
Proof.
move=> hr.
have h := @euclidean_ball_measure R n (a : XL) r hr.
have e : [set x : XL | `|x-(a : XL)| < r] = B a r.
  apply/seteqP; split=> x; by rewrite /= inner_norm_topologyE.
by rewrite e in h.
Qed.

(** Source for [subgraph_core_open_ball_intersection_inner_ball]:
    the ball centered d/r of the way from x to a stays inside the
    original radius-r ball and inside the radius-2d ball at x.
    This supplies the uniform volume used in 4.5.3, p. 476. *)
Theorem subgraph_core_open_ball_intersection_inner_ball (a x : X) r d :
  0 < d -> d <= r -> B a r x ->
  exists c : X, B c d `<=` B a r `&` B x (d+d).
Proof.
move=> hd hdr hx.
have hr : 0 < r := lt_le_trans hd hdr.
pose t := d/r.
have ht0 : 0 <= t by rewrite /t divr_ge0 ?ltW.
have ht1 : t <= 1 by rewrite /t ler_pdivrMr ?mul1r.
have htN : 0 <= 1-t by rewrite subr_ge0.
pose c := x - t *: (x-a).
have eA : c-a = (1-t) *: (x-a).
  by rewrite /c addrAC scalerBl scale1r.
have eX : c-x = -(t *: (x-a)).
  by rewrite /c addrAC subrr add0r.
have eT : t*r = d by rewrite /t divfK ?gt_eqF.
have hXA : NX (x-a) <= r := ltW hx.
have hCA : NX (c-a) <= r-d.
  rewrite eA (real_seminorm_scale hNX.1) (ger0_norm htN).
  have h := @ler_wpM2l R (1-t) htN _ _ hXA.
  have eR : (1-t)*r = r-d by rewrite mulrBl mul1r eT.
  by rewrite eR in h.
have hCX : NX (c-x) <= d.
  rewrite eX inner_normN (real_seminorm_scale hNX.1) (ger0_norm ht0).
  have h := @ler_wpM2l R t ht0 _ _ hXA.
  by rewrite eT in h.
exists c=> y hy; split.
- change (is_true (NX (y-a) < r)).
  have e : y-a = (y-c)+(c-a) by rewrite addrA subrK.
  rewrite e; apply: le_lt_trans (real_seminorm_triangle hNX.1 _ _) _.
  change (is_true (NX (y-c) < d)) in hy.
  lra.
change (is_true (NX (y-x) < d+d)).
have e : y-x = (y-c)+(c-x) by rewrite addrA subrK.
rewrite e; apply: le_lt_trans (real_seminorm_triangle hNX.1 _ _) _.
change (is_true (NX (y-c) < d)) in hy.
lra.
Qed.

End SubgraphCoreRelativeBallGeometry.
