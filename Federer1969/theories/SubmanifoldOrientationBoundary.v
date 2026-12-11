(** Federer (1969), 4.1.31(1), p.389:
    the boundary of the actual oriented
    submanifold current is supported outside B.
    The statement retains the original local
    Hausdorff finiteness and applies to every
    current with the independent integral action. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary CurrentSupportGeometry
  EuclideanSubmanifoldUP HausdorffMeasure SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  UnsignedCurrentChartGermUP CurrentChartGermBoundarySupport
  SubmanifoldOrientationChartGerm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_boundary_support]:
    the boundary-support assertion of 4.1.31(1).
    The common signed chart germ and
    the original test exterior derivative give
    the result without an added finite
    mass, normality or representation premise.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_orientation_current_boundary_support
    (R : realType) (h2 : (1+1:R)!=0) n j
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n j.+1 1%N B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) j.+1 (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n j.+1 B zeta)
    (T : @current_space R h2 n U hU j.+1)
    (hAction : @is_submanifold_orientation_current R h2 n j.+1 U hU B zeta T) :
  @current_support R h2 n U hU j (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Proof.
apply: (@current_chart_germs_boundary_support R h2 n j U hU T B).
move=> b hb.
exact: (@submanifold_orientation_chart_germ_exists R h2 n j U hU B zeta
  hBU hB hZeta T hAction b hb).
Qed.

(** Source for [submanifold_orientation_value_boundary_support]:
    the same original support law for
    the actual opaque orientation current.
    Its original all-test action is the
    only law used from the seal.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_orientation_value_boundary_support
    (R : realType) (h2 : (1+1:R)!=0) n j
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n j.+1 1%N B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) j.+1 (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n j.+1 B zeta) :
  @current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU
      (@SubmanifoldOrientationCurrent.value R h2 n j.+1 U hU B zeta
        hBU hB hFinite hZeta)) `<=` U `\` B.
Proof.
exact: (@submanifold_orientation_current_boundary_support R h2 n j U hU B zeta
  hBU hB hFinite hZeta _
  (@SubmanifoldOrientationCurrent.laws R h2 n j.+1 U hU B zeta
    hBU hB hFinite hZeta)).
Qed.
