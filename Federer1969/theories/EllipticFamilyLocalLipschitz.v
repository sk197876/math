(** Federer (1969), 5.2.2, p. 533. A common bound for
    derivatives on a ball gives a common Lipschitz bound there. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  topology.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness NormDifferentialUP NormDifferentialConvexBound
  InnerConvex NormConvexHullDiameter MetricClosedBalls EllipticEquicontinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FamilyLocalLipschitz.
Variable R : realType.
Variables X Y : lmodType R.
Variables (B : X -> X -> R) (C : Y -> Y -> R).
Hypotheses (hB : is_inner_product B) (hC : is_inner_product C).
Local Notation NX := (inner_norm hB).
Local Notation NY := (inner_norm hC).
Local Notation XT := (inner_metric_space hB).
Local Notation YT := (inner_metric_space hC).
Variable U : set XT.
Variable f : nat -> XT -> YT.
Variable D : nat -> X -> Hom X Y.
Hypothesis hf : forall i x, U x -> has_norm_differential NX NY U (f i) x (D i x).

(** Source for [elliptic_family_ball_lipschitz]: supporting
    the first compact Lipschitz claim in Federer 5.2.2, p. 533.
    The convex-ball estimate is the earlier 3.1.1 increment bound. *)
Lemma elliptic_family_ball_lipschitz (b : XT) (r M : R) :
  metric_closed_ball b r `<=` U ->
  0 <= M ->
  (forall i x v, metric_closed_ball b r x -> NY (D i x v) <= M*NX v) ->
  forall i x y, metric_closed_ball b r x -> metric_closed_ball b r y ->
    mdist (f i x) (f i y) <= M*mdist x y.
Proof.
move=> hBU hM hD i x y hx hy.
have hSet : metric_closed_ball b r = [set x : XT | NX (x-b) <= r].
  apply/seteqP; split=> z; by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have hConvex : is_inner_convex (metric_closed_ball b r).
  rewrite hSet; exact: (@norm_ball_inner_convex R X NX (inner_norm_real_norm hB) b r).
rewrite !inner_metric_distanceE.
apply: (@norm_differential_convex_bound R X Y NX NY
  (inner_norm_real_norm hB) (inner_norm_real_norm hC)
  U (metric_closed_ball b r) (f i) M hConvex hM _ x y hx hy).
move=> z hz; exists (D i z); split.
- exact: (@hf i z (@hBU z hz)).
- by move=> v; apply: hD.
Qed.

(** Source for [elliptic_family_lipschitz_modulus]: supporting
    the second locally uniform selection in Federer 5.2.2, p. 533.
    A finite derivative bound on a separate ball about each point
    suffices, even if there is no common bound on the whole domain. *)
Theorem elliptic_family_lipschitz_modulus :
  (forall b, U b -> exists r M : R, 0 < r /\ 0 <= M /\
    metric_closed_ball b r `<=` U /\
    forall i x v, metric_closed_ball b r x -> NY (D i x v) <= M*NX v) ->
  elliptic_uniform_modulus U f.
Proof.
move=> hLocal b hb e he.
have [r [M [hr [hM [hBU hBound]]]]] := hLocal b hb.
have hL := @elliptic_family_ball_lipschitz b r M hBU hM hBound.
have hMB : 0 < M+1 by rewrite addrC ltr_pwDl.
have hd : 0 < e/(M+1) by rewrite divr_gt0.
exists (Num.min r (e/(M+1))); split; first by rewrite lt_min hr hd.
move=> i x hx; rewrite lt_min=> /andP [hxr hxe].
have hBallB : metric_closed_ball b r b.
  rewrite /metric_closed_ball /= mdistxx; exact: ltW hr.
have hBallX : metric_closed_ball b r x := ltW hxr.
apply: le_lt_trans (hL i b x hBallB hBallX) _.
have hFactor : M <= M+1 by rewrite lerDl.
apply: le_lt_trans (ler_wpM2r (mdist_ge0 b x) hFactor) _.
have hCancel : (M+1)*(e/(M+1)) = e by rewrite mulrC divfK ?gt_eqF.
by rewrite -hCancel (ltr_pM2l hMB).
Qed.
End FamilyLocalLipschitz.
