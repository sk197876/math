(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). The image of the ball under a segment homothety
    lies inside the ball and within the distance cutoff used
    when exchanging the spatial and segment integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormInequalities InnerConvex InnerMetric HilbertFormCompactness
  RealNormUP NormLinearDomainLaws.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanBall.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Variables (c x : X) (r t : R).
Local Notation B := [set y : X | NX (y-c) < r].
Local Notation F y := (x+t*:(y-x)).

Theorem gt_7_16_mean_ball_image :
  B x -> 0 < t -> t <= 1 ->
  (fun y : X => F y) @` B `<=` [set z : X | B z /\ NX (z-x) < (2*r)*t].
Proof.
move=> hx ht ht1 z [y hy <-].
have eF : F y = (1-t)*:x+t*:y.
  by rewrite scalerBr -[x in x+_]scale1r !addrA addrAC -scalerBl.
split.
- rewrite eF; exact: (@norm_open_ball_convex R X NX GX c r x y hx hy t (ltW ht) ht1).
have e : y-x = (y-c)+(c-x) by rewrite addrA subrK.
have hDist : NX (y-x) < 2*r.
  rewrite {1}e.
  apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  have eN : NX (c-x) = NX (x-c) by rewrite -opprB inner_normN.
  rewrite eN.
  have eR : r+r = (2:R)*r by ring.
  by move: (ltrD hy hx); rewrite eR.
have eOff : F y-x = t*:(y-x) by rewrite addrAC subrr add0r.
rewrite eOff inner_normZ (ger0_norm (ltW ht)) mulrC.
by rewrite (ltr_pM2r ht).
Qed.

End MeanBall.
