(** Federer (1969), 4.1.31, p. 391:
    the selected original Gauss–Green
    boundary orientation is opaque.
    Only its independent unit tangent
    and actual boundary-current laws are
    exposed to later consumers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  EuclideanSubmanifoldUP CoveringFamilyUP GaussGreenOrientationUP
  GaussGreenOrientationExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Module Type GaussGreenOrientationSignature.
(** Source for [value]: the original
    boundary orientation of 4.1.31,
    p. 391, with all original
    hypotheses. No construction witness
    is part of the public interface. *)
Parameter value : forall
  (R : realType) (h2 : (1 + 1 : R) != 0) (j : nat)
  (A : set (R_n R j.+1))
  (hOpen : @open (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
  (hBound : @metric_set_bounded R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
  (hNonempty : exists x, A x)
  (hConnected : @connected (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1)))
    (@closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A))
  (hBoundary : @is_euclidean_submanifold R j.+1 j 1
    (@closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A)),
  set_type ((@closure (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A) :
      set (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1)))) ->
    real_norm_metric_space (@current_vector_mass_real_norm R h2 j.+1 j).
(** Source for [laws]: the original
    independent Gauss–Green specification, 4.1.31,
    p. 391, holds for the
    opaque field at every original
    boundary point and test form. *)
Parameter laws : forall R h2 j A hOpen hBound hNonempty hConnected hBoundary,
  @is_gauss_green_boundary_orientation R h2 j A hOpen
    (@value R h2 j A hOpen hBound hNonempty hConnected hBoundary).
End GaussGreenOrientationSignature.

Module GaussGreenOrientation : GaussGreenOrientationSignature.
(** Source for [value]: hide the
    previously proved existence witness,
    retaining only the independently specified
    original field, 4.1.31, p. 391. *)
Definition value R h2 j A hOpen hBound hNonempty hConnected hBoundary :=
  projT1 (cid (@gauss_green_boundary_orientation_exists R h2 j A hOpen
    hBound hNonempty hConnected hBoundary)).
(** Source for [laws]: expose only
    the original Gauss–Green laws of
    the hidden existence witness,
    4.1.31, p. 391. *)
Lemma laws R h2 j A hOpen hBound hNonempty hConnected hBoundary :
  @is_gauss_green_boundary_orientation R h2 j A hOpen
    (@value R h2 j A hOpen hBound hNonempty hConnected hBoundary).
Proof.
exact: (projT2 (cid (@gauss_green_boundary_orientation_exists R h2 j A hOpen
  hBound hNonempty hConnected hBoundary))).
Qed.
End GaussGreenOrientation.
