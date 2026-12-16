(** MK2, item 3.11. The preceding two results exclude the
    tangent unit ball for the first half of the curvature scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP RelativeClassUP.
From MK2 Require Import PositiveCosineZero BendingCurves.
From MK2 Require Import BendingTangentBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingHalfScale.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation EM := (inner_metric_space hP).
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation pi := (@mk2_pi R).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation relative := (@norm_class_relative R X E NX N hNX hN).

(** The two position estimates of Lemma 3.9 put the point of the
    curve in the region of Remark 3.10. This is the first step of
    item 3.11, also needed after recentering at the last maximum. *)
Lemma mk2_bending_half_scale_position a b (f : X -> E) :
  a < b -> (`[a,b] : set X) 0 -> relative `[a,b] `[a,b] f 2%N -> f 0=0 ->
  let V := D a b f in let W := D a b V in
  (forall z, (`[a,b] : set X) z -> 0 <= z -> z <= pi/2 -> N (V z)= 1 /\ N (W z)<= 1) ->
  forall t, (`[a,b] : set X) t -> 0 <= t -> t <= pi/2 ->
    mk2_bending_position_region (V 0) t (f t).
Proof.
move=> hab h0 hRel hF V W hBounds t ht ht0 hQuarter.
have [_ [hDot [_ hTrans]]] := @mk2_3_9_bending_curves R n a b f (V 0)
  hab h0 hRel hF erefl hBounds t ht ht0 hQuarter.
split; last exact hTrans.
exact: le_trans hDot (ler_norm _).
Qed.

(** Source for [mk2_3_11_bending_half_scale]: at parameters of at
    most pi/2 the curve stays outside the unit ball tangent at
    its initial point. The distance form is used to locate the
    rightmost maximum in the full bending theorem. *)
Theorem mk2_3_11_bending_half_scale a b (f : X -> E) (v : EM) :
  a < b -> (`[a,b] : set X) 0 -> relative `[a,b] `[a,b] f 2%N -> f 0=0 ->
  let V := D a b f in let W := D a b V in
  (forall z, (`[a,b] : set X) z -> 0 <= z -> z <= pi/2 -> N (V z)= 1 /\ N (W z)<= 1) ->
  N v= 1 -> B (V 0) v=0 ->
  forall t, (`[a,b] : set X) t -> 0 <= t -> t <= pi/2 ->
    1 <= N (f t-v) /\ ~ ball v 1 (f t).
Proof.
move=> hab h0 hRel hF V W hBounds hv hOrth t ht ht0 hQuarter.
have hU : N (V 0)= 1 := (hBounds 0 h0 (lexx 0) (le_trans ht0 hQuarter)).1.
have hRegion := @mk2_bending_half_scale_position a b f hab h0 hRel hF hBounds t ht ht0 hQuarter.
have hV : 1 <= N v by rewrite hv.
have [_ [_ [hDist _]]] := @mk2_3_10_tangent_ball_distances R n (V 0) v (f t) t
  hU hOrth hV ht0 hQuarter hRegion.
have [hOutside _] := @mk2_3_10_tangent_ball_exclusion R n (V 0) v t hU hOrth hV ht0 hQuarter.
exact (conj hDist (hOutside (f t) hRegion)).
Qed.
End BendingHalfScale.
