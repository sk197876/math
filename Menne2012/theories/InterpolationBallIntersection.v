(** Menne (2012), 6.2, p. 37. The ball of half the smaller radius
    about the stated point on the segment from x to a lies in both
    open balls. This is the volume estimate used in the proof of 6.3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationBallIntersection.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (R_n R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation U x r := (@metric_open_ball R X x r).

Definition menne_6_2_centre (a x : E) (rho : R) : E :=
  if N (x-a) < rho/2 then a else x+((rho/2)/N (x-a))*:(a-x).

Theorem menne_6_2_ball_intersection (a x : X) (r rho : R) :
  0 < rho <= 2*r -> U a r x ->
  U (menne_6_2_centre a x rho : X) (rho/2) `<=` U a r `&` U x rho.
Proof.
have ballE (z w : X) t : U z t w <-> N (w-z) < t.
  by rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
move=> /andP[rho0 rho_r] /ballE xr.
pose d := rho/2.
have d0 : 0 < d by rewrite /d divr_gt0 ?ltr0n.
have dd : d+d = rho by rewrite /d -splitr.
have dr : d <= r by rewrite /d ler_pdivrMr ?ltr0n // mulrC.
have triangle (y z w : E) : N (y-w) <= N (y-z)+N (z-w).
  by have bound := inner_norm_triangle IP (y-z) (z-w); rewrite addrA subrK in bound.
rewrite /menne_6_2_centre -/d; case: ltP=> [near_a | far_a].
- move=> y /ballE ay; split.
  - apply/ballE; exact: lt_le_trans ay dr.
  apply/ballE; apply: le_lt_trans (triangle y a x) _.
  by rewrite -[a-x]opprB inner_normN -dd; exact: ltrD ay near_a.
- pose v := x-a.
  have v0 : 0 < N v := lt_le_trans d0 far_a.
  pose t := d/N v.
  pose b := x+t*:(a-x).
  have t0 : 0 <= t := ltW (divr_gt0 d0 v0).
  have t1 : t <= 1 by rewrite /t ler_pdivrMr // mul1r.
  have tv : t*N v = d by rewrite /t divfK ?gt_eqF.
  have neg : a-x = -v by rewrite /v opprB.
  have from_a : N (b-a) = N v-d.
    have -> : b-a = (1-t)*:v by rewrite /b addrAC -/v neg scalerN scalerBl scale1r.
    by rewrite inner_normZ ger0_norm ?subr_ge0 // mulrBl mul1r tv.
  have from_x : N (b-x) = d.
    by rewrite /b addrAC subrr add0r neg inner_normZ ger0_norm // inner_normN tv.
  move=> y /ballE by0; split; apply/ballE.
  - apply: le_lt_trans (triangle y b a) _.
    rewrite from_a; apply: lt_trans _ xr.
    have sum := ler_ltD (lexx (N v-d)) by0.
    by move: sum; rewrite [(N v-d)+d]subrK [(N v-d)+N (y-b)]addrC.
  - apply: le_lt_trans (triangle y b x) _.
    by rewrite from_x -dd; exact: (ltr_leD by0 (lexx d)).
Qed.

End InterpolationBallIntersection.
