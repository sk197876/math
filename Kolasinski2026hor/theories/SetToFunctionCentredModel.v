(** Kolasiński, Lemma 10.11. Move the bad-set density from
    Santilli's centred coordinates to the original point and
    express its graph distance in the translated model. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls HausdorffMeasure HausdorffIsometricBijection EuclideanBallVolume PositiveRadiusLimits.
From Federer1959 Require Import ReachDefinition.
From Allard Require Import AllardGrassmann.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentredModel.
Variables (R : realType) (n m : nat) (a : R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation f := (fun z : X => (z-a : X)).
Local Notation g := (fun z : X => (a+z : X)).

Lemma mk2_10_11_centred_model_distance (M : set X) (z : X) :
  federer1959_distance (g @` M) z = federer1959_distance M (z-a).
Proof.
rewrite /federer1959_distance; congr (ereal_inf _).
apply/seteqP; split.
- move=> d [v [w Mw <-] <-]; exists w=> //.
  by rewrite opprD addrA.
- move=> d [w Mw <-]; exists (g w); first by exists w.
  by rewrite opprD addrA.
Qed.

Theorem mk2_10_11_centred_model_bad_ratio (A : set X) (T : projection_grassmann R n m)
    (m_n : (m <= n)%N) P (threshold : R -> R) (r : R) :
  let M := @santilli_3_8_polynomial_graph R n m T m_n P in
  (H (A `&` metric_closed_ball (a:X) r `&`
      [set z : X | ((threshold r)%:E < federer1959_distance (g @` M) z)%E])/(omega*r^+m)%:E)%E =
  @santilli_3_8_bad_ratio R n m T m_n (f @` A) P threshold r.
Proof.
move=> M.
have fK : cancel f g by move=> z; rewrite addrC subrK.
have gK : cancel g f by move=> z; rewrite addrAC subrr add0r.
have iso (z w : X) : mdist (f z) (f w) = mdist z w.
  by rewrite !inner_metric_distanceE opprB addrA subrK.
have centre : f a = (0:X) := subrr a.
pose B := A `&` metric_closed_ball (a:X) r `&`
  [set z : X | ((threshold r)%:E < federer1959_distance (g @` M) z)%E].
have image : f @` B = f @` A `&` metric_closed_ball (0:X) r `&`
  [set z : X | ((threshold r)%:E < @santilli_3_8_graph_distance R n m T m_n P z)%E].
  apply/seteqP; split.
  - move=> z [w [[Aw near] large] <-]; split.
    + split; first by exists w.
      by change (is_true (mdist (0:X) (f w) <= r)); rewrite -centre iso.
    by move: large; rewrite /mkset mk2_10_11_centred_model_distance.
  - move=> z [[[w Aw <-] near] large]; exists w=> //; split.
    + split=> //.
      by change (is_true (mdist (a:X) w <= r)); rewrite -iso centre.
    by rewrite /mkset mk2_10_11_centred_model_distance.
have invariant := @hausdorff_bijective_isometry_invariance R X X f g fK gK iso m B.
rewrite /santilli_3_8_bad_ratio -image invariant.
reflexivity.
Qed.

End CentredModel.
