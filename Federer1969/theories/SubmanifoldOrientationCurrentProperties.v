(** Federer (1969), 4.1.31(1), p. 389:
    the oriented Hausdorff current is locally
    rectifiable, and its boundary support
    avoids the original submanifold. The
    public opaque current is used throughout. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  EuclideanSubmanifoldUP HausdorffMeasure IntegralCurrentClassesUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationLocallyRectifiable
  SubmanifoldOrientationBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_properties]: both
    original conclusions of 4.1.31(1),
    p. 389, for the same
    actual opaque orientation current and
    every original compact subset of U. *)
Theorem submanifold_orientation_current_properties
    (R : realType) (h2 : (1+1 : R) != 0) n j
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n j.+1 1 B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
      compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))
        j.+1 (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n j.+1 B zeta) :
  let T := @SubmanifoldOrientationCurrent.value R h2 n j.+1 U hU B zeta
    hBU hB hFinite hZeta in
  @is_submanifold_orientation_current R h2 n j.+1 U hU B zeta T /\
  @is_locally_rectifiable_current R h2 n U hU j.+1 T /\
  @current_support R h2 n U hU j (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Proof.
move=> T.
have hAction := @SubmanifoldOrientationCurrent.laws R h2 n j.+1 U hU B zeta
  hBU hB hFinite hZeta.
split; first exact hAction.
split.
- exact: (@submanifold_orientation_current_locally_rectifiable R h2 n j.+1
    U hU B zeta T (ltn0Sn j) hB hBU hFinite hZeta hAction).
- exact: (@submanifold_orientation_current_boundary_support R h2 n j
    U hU B zeta hBU hB hFinite hZeta T hAction).
Qed.
