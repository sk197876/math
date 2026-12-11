(** Federer (1969), 4.1.31, pp. 389, 391:
    the original oriented current is
    locally flat. Use the already
    proved compact Hausdorff-density models
    and the original point criterion
    of 4.1.12, p. 368.
    No integer-current characterisation or
    global finite mass is needed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  CurrentSupportAgreement SmoothCompactSet EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCompactModel FlatCurrentsUP LocallyFlatPointCriterion
  HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_locally_flat]:
    the local flatness needed by
    the diffeomorphism image of 4.1.31,
    p. 391, follows from its
    preceding locally finite Hausdorff action.
    The compact model agrees on
    an actual open neighbourhood of
    each point, including points outside
    B at which B accumulates. *)
Theorem submanifold_orientation_current_locally_flat
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T : @current_space R h2 n U hU m) :
  B `<=` U -> @is_euclidean_submanifold R n m 1 B ->
  (forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
    compact K->K `<=` U->
    (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K)< +oo)%E) ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  @is_locally_flat_current R h2 n m U hU T.
Proof.
move=> hBU hB hFinite hZeta hT.
apply: (@locally_flat_point_criterion R h2 n m U hU T).2=> x hX.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose J := @smooth_compact_singleton R X NX hNX U x hX.
have [K [xi [S [W [hXi [hS [hFlat [hLocus [hOn [hW [hJW [hWK hAgree]]]]]]]]]]]] :=
  @submanifold_orientation_compact_model R h2 n m U B hU zeta hB hFinite
    hZeta T hT J.
have hOutside := @current_support_difference_agreement R h2 n m U hU T S W
  hW hAgree.
exists S; split; first exact hFlat.
move=> hSupport.
exact: (hOutside x hSupport).2 (@hJW x (erefl x)).
Qed.
