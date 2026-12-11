(** Federer (1969), 4.1.31, p. 391:
    specify the orienting field on
    the actual image f(B) independently.
    Its values are the normalized
    exterior images of the original
    orientation by the actual differential.
    Existence and selection are separate. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps ExteriorNorm CurrentCoefficientNorms
  CurrentMapDifferential SubmanifoldOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ImageOrientationSpecification.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Vectors := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variables (U B : set X) (f : X -> X).
Variable zeta : set_type (B : set XT) -> VT.
Local Notation C := (f @` B).
Local Notation CT := [the topologicalType of set_type (C : set XT)].

(** Source for [is_submanifold_diffeomorphism_orientation]:
    the field chi orienting f(B)
    in 4.1.31, p. 391,
    together with its original differential
    value. The specification retains every
    point of B and its
    actual image, not only almost
    everywhere values or chosen charts. *)
Record is_submanifold_diffeomorphism_orientation (chi : CT -> VT) : Prop := {
  (** Source: chi is a continuous simple
      unit field with the actual image
      tangent plane, 4.1.31, p. 391. *)
  submanifold_diffeomorphism_orientation_orients :
    @is_submanifold_orienting_field R h2 n m C chi;
  (** Source: the exterior differential transports
      orientation, by 4.1.30 and the
      preceding discussion, 4.1.31, p. 391.
      Its normalization is used only after
      the image vector is proved nonzero. *)
  submanifold_diffeomorphism_orientation_value :
    forall (b : set_type (B : set XT)) (c : CT),
      f (set_val b)=set_val c ->
      let v := exterior_power_map
        (hom_as_linear (@current_map_differential R n n U f (set_val b))) m (zeta b) in
      chi c=(EN v)^-1*:v
}.
End ImageOrientationSpecification.
