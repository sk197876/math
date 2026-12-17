(** Federer (1969), 4.3.10, pp. 447–448: the two closed
    ball inclusions used before and after the affine change
    in the second target variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology lra.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderBallGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M] y r).

(** Source for [slice_holder_ball_segment]: the closed ball about
    the midpoint contains the segment from a to z in Federer
    4.3.10, p. 447. The diameter estimate gives the factor 2r. *)
Lemma slice_holder_ball_segment (a z c : M) (r t : R) :
  B c r a -> B c r z -> 0 <= t -> t <= 1 ->
  B c r (a + t *: (z - a)) /\ N (z - a) <= 2 * r.
Proof.
move=> ha hz ht ht1.
change (is_true (mdist c a <= r)) in ha.
change (is_true (mdist c z <= r)) in hz.
rewrite !real_norm_metric_distanceE in ha hz.
rewrite (real_seminorm_subtract hN.1 c a) in ha.
rewrite (real_seminorm_subtract hN.1 c z) in hz.
have ht0 : 0 <= 1-t by rewrite subr_ge0.
split.
- change (is_true (mdist c (a + t *: (z-a)) <= r)).
  rewrite real_norm_metric_distanceE (real_seminorm_subtract hN.1 c).
  have hD : z-a = (z-c)-(a-c) by rewrite opprB addrA subrK.
  have hL : a + t *: (z-a) - c = (a-c) + t *: (z-a) by rewrite addrAC.
  have hE : a + t *: (z-a) - c = (1-t) *: (a-c) + t *: (z-c).
    by rewrite hL hD scalerBr scalerBl scale1r
      (addrC (t *: (z-c)) (- (t *: (a-c)))) addrA.
  rewrite hE.
  apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
  rewrite !(real_seminorm_scale hN.1) !ger0_norm ?subr_ge0 //.
  have hStep := lerD (ler_wpM2l ht0 ha) (ler_wpM2l ht hz).
  apply: le_trans hStep _.
  by rewrite -mulrDl subrK mul1r.
- have h := real_seminorm_triangle hN.1 (z-c) (c-a).
  rewrite addrA subrK (real_seminorm_subtract hN.1 c a) in h.
  apply: le_trans h _.
  have := lerD hz ha.
  lra.
Qed.

(** Source for [slice_holder_shifted_ball_subset]: in the
    change of variables in Federer 4.3.10, p. 447, the new ball
    about y+t(c-a) with radius tr stays inside B(c,r+rho). *)
Lemma slice_holder_shifted_ball_subset (a c y : M) (r rho t : R) :
  B c r a -> B a rho y -> 0 <= t -> t <= 1 ->
  B (y + t *: (c-a)) (t*r) `<=` B c (r+rho).
Proof.
move=> ha hy ht ht1 w hw.
have ht0 : 0 <= 1-t by rewrite subr_ge0.
change (is_true (mdist c a <= r)) in ha.
change (is_true (mdist a y <= rho)) in hy.
change (is_true (mdist (y+t*:(c-a)) w <= t*r)) in hw.
rewrite !real_norm_metric_distanceE in ha hy hw.
rewrite (real_seminorm_subtract hN.1 a y) in hy.
rewrite (real_seminorm_subtract hN.1 (y+t*:(c-a)) w) in hw.
change (is_true (mdist c w <= r+rho)).
rewrite real_norm_metric_distanceE (real_seminorm_subtract hN.1 c w).
have hChain (u v q : X) : u - q = (u - v) + (v - q) by rewrite addrA subrK.
have hMiddle : (y+t*:(c-a))-c = (y-a) + (1-t) *: (a-c).
  rewrite (addrAC y (t *: (c-a)) (- c)) (hChain y a c) -addrA.
  by rewrite scalerBl scale1r -(opprB a c) scalerN.
have hE : w - c = (w-(y+t*:(c-a))) + (y-a) + (1-t) *: (a-c).
  by rewrite (hChain w (y+t*:(c-a)) c) hMiddle addrA.
rewrite hE.
apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
apply: le_trans (lerD (real_seminorm_triangle hN.1 _ _) (lexx (N ((1-t) *: (a-c))))) _.
rewrite (real_seminorm_scale hN.1) ger0_norm ?subr_ge0 //.
rewrite (real_seminorm_subtract hN.1 a c).
have hStep := lerD (lerD hw hy) (ler_wpM2l ht0 ha).
apply: le_trans hStep _.
by rewrite mulrBl mul1r; lra.
Qed.
End SliceHolderBallGeometry.
