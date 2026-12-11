(** Federer (1969), 4.1.31(1), p. 389:
    the actual orientation current is opaque.
    Its public law is the independently
    specified original Hausdorff integral on
    every test; the preceding existence proof
    and its auxiliary extension stay hidden. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces EuclideanSubmanifoldUP HausdorffMeasure
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Module Type SubmanifoldOrientationCurrentSignature.
(** Source for [value]: the original
    (H^m restricted to B) wedge zeta,
    4.1.31(1), p. 389, with its
    actual open domain and literal local
    Hausdorff finiteness. *)
Parameter value : forall (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1 B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta),
  @current_space R h2 n U hU m.

(** Source for [laws]: the original
    all-test Hausdorff action of the
    orientation current, 4.1.31(1), p. 389,
    and oriented integration on p. 391. *)
Parameter laws : forall (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1 B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta),
  @is_submanifold_orientation_current R h2 n m U hU B zeta
    (@value R h2 n m U hU B zeta hBU hB hFinite hZeta).
End SubmanifoldOrientationCurrentSignature.

Module SubmanifoldOrientationCurrent : SubmanifoldOrientationCurrentSignature.
(** Source for [value]: seal the
    independently proved existence witness for
    4.1.31(1), p. 389. No auxiliary
    field or proof object becomes a
    new assumption. *)
Definition value (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1 B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta) :
    @current_space R h2 n U hU m :=
  projT1 (cid (@submanifold_orientation_current_exists R h2 n m U hU B zeta
    hBU hB hFinite hZeta)).

(** Source for [laws]: the opaque
    current satisfies its independent original
    all-test integral law, 4.1.31(1), p. 389. *)
Lemma laws (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1 B)
    (hFinite : forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))), compact K -> K `<=` U ->
      (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K) < +oo)%E)
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta) :
  @is_submanifold_orientation_current R h2 n m U hU B zeta
    (@value R h2 n m U hU B zeta hBU hB hFinite hZeta).
Proof.
exact: (projT2 (cid (@submanifold_orientation_current_exists R h2 n m U hU B zeta
  hBU hB hFinite hZeta))).
Qed.
End SubmanifoldOrientationCurrent.
