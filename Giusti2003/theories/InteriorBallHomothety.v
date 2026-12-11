(** Giusti (2003), section 10.2, (10.35).
    The centered balls used in the volume comparison transform
    to one another under positive homotheties. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  MeasureUP MeasureRestriction MetricClosedBalls CoveringFamilyUP TopologicalBorel BorelRegularMeasureUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorBallHomothety.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation B z r := [set x : E | NX (x-z)<r].
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem giusti_10_35_ball_open_interior (z : E) r :
  forall x, B z r x -> norm_domain_interior NX (B z r) x.
Proof. exact: (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) z r). Qed.

Theorem giusti_10_35_ball_restricted_measure (z : E) r :
  0 < r ->
  let b := (@euclidean_unit_ball_volume R m)*r^+m in
  0 < b /\ measure_measurable Leb (B z r) /\ measure_restrict Leb (B z r) setT=b%:E.
Proof.
move=> hr b.
split; first exact: mulr_gt0 (@euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
split.
- have e0 : B z r=metric_open_ball z r.
    apply: funext=> x.
    change ((is_true (NX (x-z)<r)) = (is_true (mdist z x<r))).
    by rewrite (metric_sym z x) inner_metric_distanceE.
  rewrite e0.
  apply: (@borel_regular_borel_measurable R E Leb (@euclidean_lebesgue_is_measure R m)
    (@euclidean_lebesgue_borel_regular R m)).
  exact: open_borel_set (@metric_open_ball_open R E z r).
have e0 : B z r=[set x : E | `|x-z| < r].
  by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
by rewrite /measure_restrict setIT e0 /b euclidean_ball_measure.
Qed.

Theorem giusti_10_35_ball_homothety_preimage t r :
  0 < t ->
  (fun x : E => (t*:x : E)) @^-1` (B (0:E) (t*r)) = B (0:E) r.
Proof.
move=> ht; apply/seteqP; split=> x.
all: rewrite /preimage /= !subr0 inner_normZ (ger0_norm (ltW ht)) ltr_pM2l //.
Qed.

Theorem giusti_10_35_ball_homothety_image t r :
  0 < t ->
  (fun x : E => (t*:x : E)) @` (B (0:E) r) = B (0:E) (t*r).
Proof.
move=> ht.
pose tau x := (t*:x : E).
pose inv x := (t^-1*:x : E).
have hTau : cancel inv tau by move=> x; rewrite /inv /tau scalerA mulfV ?gt_eqF // scale1r.
have e := @giusti_10_35_ball_homothety_preimage t r ht.
apply/seteqP; split=> x.
- move=> [y hy <-]; change ((tau @^-1` (B (0:E) (t*r))) y).
  by rewrite e.
move=> hx; exists (inv x); last exact: (hTau x).
rewrite -e; change (B (0:E) (t*r) (tau (inv x))).
by rewrite hTau.
Qed.
End InteriorBallHomothety.
