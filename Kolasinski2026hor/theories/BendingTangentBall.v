(** MK2, Remark 3.10. The longitudinal and transverse bounds
    put the point outside the unit ball with normal centre. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  MetricClosedBalls RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed.
From MK2 Require Import PositiveCosineZero.
From MK2 Require Import BendingCurveProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingTangentBall.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation EM := (inner_metric_space hP).
Local Notation P := (@mk2_transverse_projection R n).
Local Notation pi := (@mk2_pi R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation HT := (@CircularTrigonometry.laws R).

(** The set A in the statement of Remark 3.10. *)
Definition mk2_bending_position_region (u : E) (t : R) : set EM :=
  [set x | s t <= `|B x u| /\ N (P u x) <= 1-c t].

(** The displayed estimates, with precisely the strict inequalities
    obtained when the normal centre has length greater than one. *)
Lemma mk2_3_10_tangent_ball_distances (u v x : E) (t : R) :
  N u= 1 -> B u v=0 -> 1 <= N v -> 0 <= t -> t <= pi/2 ->
  mk2_bending_position_region u t x ->
  c t <= N (P u v)-N (P u x) /\ N (P u v)-N (P u x) <= N (P u (v-x)) /\
  1 <= N (x-v) /\ (1 < N v -> c t < N (P u v)-N (P u x) /\ 1 < N (x-v)).
Proof.
move=> hu hv hV ht0 hQuarter [hLong hTrans].
have [_ [hC0 [_ hS0]]] := @mk2_bending_quarter_turn R t ht0 hQuarter.
have hv' : B v u=0 by rewrite (inner_symmetric hP v u).
have hPv : P u v=v by rewrite mk2_transverse_projectionE hv' scale0r subr0.
have hSum : P u x+P u (v-x) = P u v.
  by rewrite (linB (hom_linear (P u))) addrC subrK.
have hTri := inner_norm_triangle hP (P u x) (P u (v-x)).
rewrite hSum in hTri.
have hLower : c t <= N (P u v)-N (P u x).
  rewrite hPv; clear - hV hTrans; lra.
have hReverse : N (P u v)-N (P u x) <= N (P u (v-x)).
  clear - hTri; lra.
have hDot : B (x-v) u=B x u by rewrite (bilBl (inner_bilinear hP)) hv' subr0.
have hPyth := @mk2_transverse_projection_pythagoras R n u (x-v) hu.
rewrite hDot in hPyth.
have hNorm : N (P u (v-x))=N (P u (x-v)).
  rewrite !(linB (hom_linear (P u))).
  exact: (real_seminorm_subtract (inner_norm_real_norm hP).1).
have hLongSq : (s t)^+2 <= (B x u)^+2.
  have hSq : (s t)^+2 <= `|B x u|^+2 by rewrite (ler_sqr hS0 (normr_ge0 _)).
  by rewrite -normrX ger0_norm ?sqr_ge0 in hSq.
have hCircle := circular_trig_unit HT t.
split; first exact hLower.
split; first exact hReverse.
split.
- have hPC : c t <= N (P u (x-v)) by rewrite -hNorm; exact: le_trans hLower hReverse.
  have hPCSq : (c t)^+2 <= (N (P u (x-v)))^+2.
    by rewrite (ler_sqr hC0 (inner_norm_nonnegative hP _)).
  rewrite -(ler_sqr ler01 (inner_norm_nonnegative hP _)) expr1n hPyth -hCircle.
  rewrite [(c t)^+2+(s t)^+2]addrC; exact: lerD hLongSq hPCSq.
- move=> hv1.
  have hStrict : c t < N (P u v)-N (P u x).
    rewrite hPv; clear - hv1 hTrans; lra.
  split; first exact hStrict.
  have hPC : c t < N (P u (x-v)) by rewrite -hNorm; exact: lt_le_trans hStrict hReverse.
  have hPCSq : (c t)^+2 < (N (P u (x-v)))^+2.
    by rewrite (ltr_sqr hC0 (inner_norm_nonnegative hP _)).
  rewrite -(ltr_sqr ler01 (inner_norm_nonnegative hP _)) expr1n hPyth -hCircle.
  rewrite [(c t)^+2+(s t)^+2]addrC; exact: ler_ltD hLongSq hPCSq.
Qed.

(** Source for [mk2_3_10_tangent_ball_exclusion]: the two inclusions
    in the complement of the open and closed actual metric balls. *)
Theorem mk2_3_10_tangent_ball_exclusion (u v : EM) (t : R) :
  N u= 1 -> B u v=0 -> 1 <= N v -> 0 <= t -> t <= pi/2 ->
  mk2_bending_position_region u t `<=` ~` (ball v 1) /\
  (1 < N v -> mk2_bending_position_region u t `<=` ~` (metric_closed_ball v 1)).
Proof.
move=> hu hv hV ht0 ht; split.
- move=> x hx hBall.
  have [_ [_ [hDist _]]] := @mk2_3_10_tangent_ball_distances u v x t hu hv hV ht0 ht hx.
  have hNear : mdist x v < 1.
    rewrite (metric_sym x v); by move: hBall; rewrite ballEmdist.
  have hBad : (1 < 1 :> R) := le_lt_trans hDist hNear.
  by rewrite ltxx in hBad.
- move=> hv1 x hx hBall.
  have [_ [_ [_ hStrict]]] := @mk2_3_10_tangent_ball_distances u v x t hu hv hV ht0 ht hx.
  have hDist := (hStrict hv1).2.
  have hNear : mdist x v <= 1 by rewrite (metric_sym x v).
  have hBad : (1 < 1 :> R) := lt_le_trans hDist hNear.
  by rewrite ltxx in hBad.
Qed.
End BendingTangentBall.
