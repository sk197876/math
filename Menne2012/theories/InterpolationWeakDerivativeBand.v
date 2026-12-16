(** Menne (2012), Lemma 6.1, p. 37, at the endpoint [zeta = 1].
    For the level truncations used with the weak convolution
    estimate, Gilbarg--Trudinger 7.6 gives the weak derivative on
    each half-open band. The bands used together are disjoint. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevPositivePart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakDerivativeBand.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation T := (real_norm_metric_space (inner_norm_real_norm IP)).
Variable U : set T.
Hypothesis interior : forall x, U x -> norm_domain_interior N U x.

Definition menne_6_1_band (a b : R) (u : X -> R) x :=
  Num.max (u x-a) 0 - Num.max (u x-b) 0.

Lemma menne_6_1_band_zero (a b : R) (u : X -> R) x :
  a <= b -> u x <= a -> menne_6_1_band a b u x = 0.
Proof.
move=> ab below.
have lower : u x-a <= 0 by rewrite subr_le0.
have upper : u x-b <= 0 by rewrite subr_le0; exact: le_trans below ab.
by rewrite /menne_6_1_band (max_r lower) (max_r upper) subrr.
Qed.

Lemma menne_6_1_band_top (a b : R) (u : X -> R) x :
  a <= b -> b <= u x -> menne_6_1_band a b u x = b-a.
Proof.
move=> ab above.
have lower : 0 <= u x-a by rewrite subr_ge0; exact: le_trans ab above.
have upper : 0 <= u x-b by rewrite subr_ge0.
by rewrite /menne_6_1_band (max_l lower) (max_l upper); ring.
Qed.

Theorem menne_6_1_weak_derivative_band (a b : R) (u w : X -> R) (i : 'I_m) :
  a <= b -> has_weak_derivative interior (gt_one_coordinate_multiindex i) u w ->
  has_weak_derivative interior (gt_one_coordinate_multiindex i) (menne_6_1_band a b u)
    (fun x => if a < u x <= b then w x else 0).
Proof.
move=> ab deriv.
have shifted c : has_weak_derivative interior (gt_one_coordinate_multiindex i)
    (fun x => u x-c) w.
  have h := @gt_7_6_weak_derivative_affine R m U interior 1 (-c) u w i deriv.
  have f_eq : (fun x => 1*u x-c) = (fun x => u x-c) by apply: funext=> x; rewrite mul1r.
  have w_eq : (fun x => 1*w x) = w by apply: funext=> x; rewrite mul1r.
  by rewrite f_eq w_eq in h.
have lo := gt_7_6_positive_part (shifted a).
have hi := gt_7_6_positive_part (shifted b).
have neg_hi := gt_7_6_weak_derivative_affine (-1) 0 hi.
have h := weak_derivative_add lo neg_hi.
have values :
    (fun x => Num.max (u x-a) 0 + (-1*Num.max (u x-b) 0+0))
      = menne_6_1_band a b u.
  by apply: funext=> x; rewrite /menne_6_1_band mulN1r addr0.
have derivatives :
    (fun x => (if 0 < u x-a then w x else 0)
      + -1*(if 0 < u x-b then w x else 0))
      = (fun x => if a < u x <= b then w x else 0).
  apply: funext=> x; rewrite !subr_gt0.
  case hx : (b < u x).
  - by rewrite (le_lt_trans ab hx) leNgt hx mulN1r subrr.
  by rewrite leNgt hx andbT mulr0 addr0.
by rewrite values derivatives in h.
Qed.

End InterpolationWeakDerivativeBand.
