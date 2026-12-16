(** Santilli (2019), Theorem 3.14, pp. 1028–1030.
    The approximate tangent plane of the set is the base plane
    of its polynomial model. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  MetricClosedBalls HausdorffMeasure MeasureBasic MeasureRestriction
  MeasureApproximateTangentUP GrassmannSubspaces ModuleQuotient SubspaceCarrier.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateTangentPlane
  ApproximateTangentOuter ApproximateModelNormalTails ApproximateTangentTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateModelTangent.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m) (m_n : (m <= n)%N).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R X m).
Local Notation U := (grassmann_val (orthogonal_projector_image (projection_grassmannP T))).
Local Notation Q := (orthogonal_projector_perp (set_val T : Hom E E)).
Variables (A : set X) (a : X) (k : nat) (alpha : R).

Theorem santilli_3_14_model_plane_is_approximate_tangent P :
  (0 < m)%N -> (0 < k)%N -> @santilli_3_8_candidate R n m T m_n A a k alpha P ->
  measure_approximate_tangent_cone hN (measure_restrict H A) m a = U.
Proof.
move=> m0 k0 [_ P0 dP cylinder_mass [bad _]].
pose A0 := (fun z : X => (z-a:X)) @` A.
have measure_A0 := measure_restrict_is_measure (@hausdorff_measure_is_measure R X m) A0.
have tails := @santilli_3_14_model_normal_height_tails R n m T m_n P A0 k
  k0 P0 dP (fun e e0 => (bad e e0).1).
rewrite (@santilli_3_14_translate_approximate_tangent R n m A a) -/A0.
apply/seteqP; split.
- apply: (@santilli_3_6_approximate_tangent_in_plane R n m T (measure_restrict H A0) 0 m0 measure_A0).
  move=> e eta e0 eta0; have [d [d0 bounds]] := tails e eta e0 eta0.
  exists d; split=> // r near.
  have sets : @metric_closed_ball R Y 0 r `&` [set z : Y | e*r < N (Q (z-0))] =
      @metric_closed_ball R X 0 r `&` [set z : X | e*r < N (Q z)].
    apply/seteqP; split=> z [ball_z tilt_z]; split.
    + change (is_true (mdist (0:Y) (z:Y) <= r)) in ball_z.
      by change (is_true (mdist (0:X) (z:X) <= r)); rewrite inner_metric_distanceE -real_norm_metric_distanceE.
    + by move: tilt_z; rewrite /mkset subr0.
    + change (is_true (mdist (0:X) (z:X) <= r)) in ball_z.
      by change (is_true (mdist (0:Y) (z:Y) <= r)); rewrite real_norm_metric_distanceE -inner_metric_distanceE.
    by move: tilt_z; rewrite /mkset subr0.
  by rewrite /measure_restrict sets; exact: bounds.
exact: (@santilli_3_14_plane_in_approximate_tangent R n m T A0 cylinder_mass).
Qed.

End ApproximateModelTangent.
