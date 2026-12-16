(** Menne (2012), proof of Lemma 6.1. The inner domains on
    which the weak gradient of the mollification is given by
    the mollified weak gradient remain open and convex. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology
  InnerConvex MetricClosedBalls HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws ExtendedRealReciprocalBounds.
From GT2001 Require Import LocalMollification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationInteriorConvex.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Variable U : set X.
Local Notation core h := (@gt_7_3_interior_domain R m (U : set Y) h).

Lemma menne_6_1_interior_nested h t : h <= t -> core t `<=` core h.
Proof.
move=> ht x [r [tr included]]; exists r; split=> //.
exact: le_lt_trans ht tr.
Qed.

Lemma menne_6_1_interior_subset h : 0 <= h -> core h `<=` U.
Proof.
move=> h0 x [r [hr included]]; apply: included.
by rewrite subrr inner_norm0; exact: ltW (le_lt_trans h0 hr).
Qed.

Theorem menne_6_1_interior_convex h :
  is_inner_convex U -> is_inner_convex (core h).
Proof.
move=> convex x y [rx [hx ball_x]] [ry [hy ball_y]] t t0 t1.
pose b := (1-t)*:x+t*:y.
exists (Num.min rx ry); split; first by rewrite lt_min hx hy.
move=> z hz.
have zx : N (z-b) <= Num.min rx ry := hz.
have min_x : Num.min rx ry <= rx by rewrite ge_min lexx.
have min_y : Num.min rx ry <= ry by rewrite ge_min lexx orbT.
have at_x : U (x+(z-b)).
  apply: ball_x; rewrite addrAC subrr add0r; exact: le_trans zx min_x.
have at_y : U (y+(z-b)).
  apply: ball_y; rewrite addrAC subrr add0r; exact: le_trans zx min_y.
have point := convex _ _ at_x at_y t t0 t1.
have equal : (1-t)*:(x+(z-b))+t*:(y+(z-b)) = z.
  have regroup : ((1-t)*:x+(1-t)*:(z-b))+(t*:y+t*:(z-b)) =
      b+((1-t)*:(z-b)+t*:(z-b)) by rewrite /b addrACA.
  rewrite (scalerDr (1-t) x (z-b)) (scalerDr t y (z-b)) regroup -scalerDl subrK scale1r.
  by rewrite addrC subrK.
by rewrite equal in point.
Qed.

Theorem menne_6_1_interior_open h : open (core h : set X).
Proof.
rewrite openE=> x [r [hr included]].
have margin0 : 0 < r-h by rewrite subr_gt0.
apply: (metricType_numDomainType.nbhs_mdistP x (core h : set X)).2.
exists (r-h); first exact: margin0.
move=> y close_y.
have near_y : N (y-x) < r-h.
  change (is_true (N (x-y) < r-h)) in close_y.
  by move: close_y; rewrite -[x-y]opprB inner_normN.
exists (r-N (y-x)); split; first by lra.
move=> z hz; apply: included.
have equal : z-x = (z-y)+(y-x) by rewrite addrA subrK.
rewrite equal; apply: le_trans (inner_norm_triangle IP _ _) _.
by rewrite -lerBrDr.
Qed.

Theorem menne_6_1_interior_exhaustion :
  open U -> (\bigcup_j core ((j.+1%:R:R)^-1))=U.
Proof.
move=> open_U; apply/seteqP; split=> x.
- move=> [j _ [r [hr included]]]; apply: included.
  have inv0 : 0 < (j.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
  by rewrite subrr inner_norm0; exact: ltW (lt_trans inv0 hr).
move=> Ux.
have nbhs_U : nbhs (x:X) U by move: open_U; rewrite openE=> h; exact: h x Ux.
have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP (x:X) U).1 nbhs_U.
have half0 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
have [j hj] := positive_reciprocal_nat_small half0.
exists j=> //; exists (d/2); split=> // y hy; apply: ball.
change (is_true (N (x-y) < d)).
rewrite -[x-y]opprB inner_normN.
apply: le_lt_trans hy _.
by rewrite ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l // ltr1n.
Qed.

End InterpolationInteriorConvex.
