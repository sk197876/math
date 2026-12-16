(** Santilli (2019), proof of Theorem 3.14. Translating the
    set and centre preserves the approximate tangent directions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric MetricClosedBalls
  HausdorffMeasure HausdorffIsometricBijection MeasureBasic MeasureRestriction
  MetricDensities MeasureApproximateTangentUP MeasureApproximateTangentCriterion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateTangentTranslation.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R X m).
Variables (A : set X) (a : X).
Local Notation f := (fun z : X => (z-a:X)).
Local Notation g := (fun z : X => (a+z:X)).
Local Notation tangent B b := (measure_approximate_tangent_cone hN (measure_restrict H B) m b).

Local Lemma fK : cancel f g.
Proof. by move=> z; rewrite addrC subrK. Qed.

Local Lemma gK : cancel g f.
Proof. by move=> z; rewrite addrAC subrr add0r. Qed.

Local Lemma iso (z w : X) : mdist (f z) (f w) = mdist z w.
Proof. by rewrite !inner_metric_distanceE opprB addrA subrK. Qed.

Theorem santilli_3_14_translate_approximate_tangent : tangent A a = tangent (f @` A) 0.
Proof.
have measure_H := @hausdorff_measure_is_measure R X m.
have measure_A := measure_restrict_is_measure measure_H A.
have measure_fA := measure_restrict_is_measure measure_H (f @` A).
have centre (w : X) : mdist (0:Y) (f w:Y) = mdist (a:Y) (w:Y).
  by rewrite !real_norm_metric_distanceE sub0r opprB.
have same v e :
    @upper_metric_density R Y m (measure_restrict (measure_restrict H A)
        (approximate_direction_cone N a v e)) a =
    @upper_metric_density R Y m (measure_restrict (measure_restrict H (f @` A))
        (approximate_direction_cone N 0 v e)) 0.
  rewrite /upper_metric_density; apply: congr1.
  apply: funext=> r; rewrite /metric_ball_density /measure_restrict.
  pose D b := approximate_direction_cone N b v e.
  pose B b := @metric_closed_ball R Y b r.
  have dir (w : X) : D a w <-> D 0 (f w).
    by rewrite /D /approximate_direction_cone /mkset subr0.
  have image : f @` (A `&` (D a `&` B a)) = (f @` A) `&` (D 0 `&` B 0).
    apply/seteqP; split.
    - move=> z [w [Aw [Dw Bw]] <-]; split; first by exists w.
      split; first exact: (dir w).1 Dw.
      by change (is_true (mdist (0:Y) (f w:Y) <= r)); rewrite centre.
    - move=> z [[w Aw <-] [Dw Bw]]; exists w=> //; split=> //.
      split; first exact: (dir w).2 Dw.
      by change (is_true (mdist (a:Y) (w:Y) <= r)); rewrite -centre.
  by rewrite -image (@hausdorff_bijective_isometry_invariance R X X f g fK gK iso m).
apply/seteqP; split=> v.
- move/(@measure_approximate_tangent_directional_criterion R E N hN _ m a v measure_A).1=> h.
  apply: (@measure_approximate_tangent_directional_criterion R E N hN _ m 0 v measure_fA).2=> e e0.
  by rewrite -same; exact: h.
- move/(@measure_approximate_tangent_directional_criterion R E N hN _ m 0 v measure_fA).1=> h.
  apply: (@measure_approximate_tangent_directional_criterion R E N hN _ m a v measure_A).2=> e e0.
  by rewrite same; exact: h.
Qed.

Lemma santilli_3_14_translate_lower_density :
  lower_metric_density m (measure_restrict H A) a =
  lower_metric_density m (measure_restrict H (f @` A)) (0:X).
Proof.
have centre : f a = (0:X) := subrr a.
rewrite /lower_metric_density; apply: congr1; apply: funext=> r.
rewrite /metric_ball_density /measure_restrict.
have image : f @` (A `&` metric_closed_ball a r) =
    (f @` A) `&` metric_closed_ball (0:X) r.
  apply/seteqP; split.
  - move=> z [w [Aw Bw] <-]; split; first by exists w.
    by change (is_true (mdist (0:X) (f w) <= r)); rewrite -centre iso.
  - move=> z [[w Aw <-] Bw]; exists w=> //; split; first exact Aw.
    by change (is_true (mdist a w <= r)); rewrite -iso centre.
by rewrite -image (@hausdorff_bijective_isometry_invariance R X X f g fK gK iso m).
Qed.

End ApproximateTangentTranslation.
