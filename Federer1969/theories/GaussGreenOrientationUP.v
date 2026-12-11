(** Federer (1969), 4.1.31, p. 391:
    independent specification of the
    boundary orientation in the original
    Gauss–Green theorem. The actual
    boundary current must have the
    original oriented Hausdorff action on
    every original test form. No
    chosen field or construction occurs
    in the specification. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  EuclideanCharacteristicCurrent EuclideanDistributionMeasureContext
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_gauss_green_boundary_orientation]:
    the original conclusion
    boundary(E_A)=(H^(n-1) restricted to B) wedge zeta,
    4.1.31, p. 391. The
    orientation retains all original points
    of B, and the current
    equality is specified by its
    exact all-test Hausdorff integrals. *)
Definition is_gauss_green_boundary_orientation
    (R : realType) (h2 : (1 + 1 : R) != 0) (j : nat)
    (A : set (R_n R j.+1))
    (hOpen : @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (zeta : set_type ((@closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A) :
        set (real_norm_metric_space
          (inner_norm_real_norm (@euclidean_inner_productP R j.+1)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 j.+1 j)) : Prop :=
  let X := R_n R j.+1 in
  let NX := inner_norm (@euclidean_inner_productP R j.+1) in
  let XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R j.+1)) in
  let Full := fun _ : X => True in
  let hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x in
  let B := @closure XT A `\` A in
  @is_submanifold_orienting_field R h2 j.+1 j B zeta /\
  @is_submanifold_orientation_current R h2 j.+1 j Full hFull B zeta
    (@current_boundary R h2 j.+1 j Full hFull
      (@euclidean_characteristic_current R h2 j.+1 A
        (@euclidean_distribution_measure_open R j.+1 A hOpen))).
