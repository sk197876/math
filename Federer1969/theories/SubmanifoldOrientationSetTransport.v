(** Federer (1969), 4.1.31, pp. 389–390:
    overlapping manifold sections may be
    written as equal ambient point sets.
    Transport the original relative orientation
    and its actual integral action through
    that equality. Field values are compared
    at the same ambient point; membership
    proofs do not distinguish orientations. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orienting_field_set_transport]:
    the same original field on an
    equal manifold section has exactly
    the four orienting laws of
    4.1.31, p. 389. This
    supporting typing law adds no
    point or field outside that section. *)
Theorem submanifold_orienting_field_set_transport
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (A B : set (R_n R n))
    (zeta : set_type (A : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (eta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)) :
  A=B ->
  (forall a b, set_val a=set_val b -> zeta a=eta b) ->
  @is_submanifold_orienting_field R h2 n m A zeta ->
  @is_submanifold_orienting_field R h2 n m B eta.
Proof.
move=> hSet hValues hOrientation; subst B.
have hEqual : zeta=eta.
  apply: funext=>a; exact: (@hValues a a (erefl _)).
by rewrite hEqual in hOrientation.
Qed.

(** Source for [submanifold_orientation_current_set_transport]:
    the original Hausdorff integral action
    on an equal section is unchanged,
    supporting the overlap comparisons of
    4.1.31(2), p. 390. Every
    original test and its original
    current value are retained literally. *)
Theorem submanifold_orientation_current_set_transport
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A B : set (R_n R n))
    (zeta : set_type (A : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (eta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T : @current_space R h2 n U hU m) :
  A=B ->
  (forall a b, set_val a=set_val b -> zeta a=eta b) ->
  @is_submanifold_orientation_current R h2 n m U hU A zeta T ->
  @is_submanifold_orientation_current R h2 n m U hU B eta T.
Proof.
move=> hSet hValues hAction; subst B.
have hEqual : zeta=eta.
  apply: funext=>a; exact: (@hValues a a (erefl _)).
by rewrite hEqual in hAction.
Qed.
