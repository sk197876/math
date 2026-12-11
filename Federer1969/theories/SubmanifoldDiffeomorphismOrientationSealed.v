(** Federer (1969), 4.1.31, p. 391:
    select the image orientation only
    after its independent existence theorem.
    The opaque field exposes the
    original all-point normalized differential law
    and the original orienting-field clauses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentCoefficientNorms
  SubmanifoldOrientationUP SubmanifoldDiffeomorphismOrientationUP SubmanifoldDiffeomorphismOrientationExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Module Type SubmanifoldDiffeomorphismOrientationSignature.
(** Source for [value]: the original
    field chi orienting f(B),
    4.1.31, p. 391. *)
Parameter value : forall (R : realType) (h2 : (1+1:R)!=0) n m
    (U V B : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (hBU : B `<=` U) (hPositive : (0<m)%N)
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta),
  set_type ((f @` B) : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).
(** Source for [laws]: the original
    all-point differential values and the
    orienting-field clauses, 4.1.31, p. 391. *)
Parameter laws : forall (R : realType) (h2 : (1+1:R)!=0) n m
    (U V B : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (hBU : B `<=` U) (hPositive : (0<m)%N)
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta),
  @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta
    (@value R h2 n m U V B f g hD hBU hPositive zeta hZeta).
End SubmanifoldDiffeomorphismOrientationSignature.

Module SubmanifoldDiffeomorphismOrientation : SubmanifoldDiffeomorphismOrientationSignature.
(** Source for [value]: seal the
    proved independent field existence in
    4.1.31, p. 391. *)
Definition value (R : realType) (h2 : (1+1:R)!=0) n m
    (U V B : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (hBU : B `<=` U) (hPositive : (0<m)%N)
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta) :
  set_type ((f @` B) : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m) :=
  projT1 (cid (@submanifold_diffeomorphism_orientation_exists R h2 n m U V B f g hD hBU hPositive zeta hZeta)).
(** Source for [laws]: the opaque
    selected field retains the original
    independent laws, 4.1.31, p. 391. *)
Lemma laws (R : realType) (h2 : (1+1:R)!=0) n m
    (U V B : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (hBU : B `<=` U) (hPositive : (0<m)%N)
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta) :
  @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta
    (@value R h2 n m U V B f g hD hBU hPositive zeta hZeta).
Proof. exact: (projT2 (cid (@submanifold_diffeomorphism_orientation_exists R h2 n m U V B f g hD hBU hPositive zeta hZeta))). Qed.
End SubmanifoldDiffeomorphismOrientation.
