(** Federer (1969), 4.1.31(2), p. 390:
    the local orienting fields live on
    their original carriers inside C.
    Regard them as fields on the
    corresponding open subsets of C's
    actual point type. Their original
    weighted overlap equations are unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldConstancyPatchUP
  SubmanifoldComponentConstancyUP SubmanifoldComponentPatchTopology
  SubmanifoldConstancyPatchOverlap CurrentSimpleVectorEuclideanNorm
  IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentPatchField.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation Q := (@component_patch_carrier R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).
Local Notation eta := (fun i => @component_patch_field R h2 n j U hU B C T i).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).
Local Notation P := (@component_patch_on_component R h2 n j U hU B a T).

(** Source for [component_patch_relative_lift]: the
    inclusion of a local point in
    its original Q, in the
    union of orienting fields on
    p. 390. Membership proofs retain
    the same ambient point.
    See Federer 4.1.31(2), p. 390. *)
Definition component_patch_relative_lift (i : I)
    (b : set_type (P i)) : set_type ((Q i) : set XT) :=
  exist _ (set_val (set_val b)) (mem_set (set_valP b)).

(** Source for [component_patch_relative_field]: the
    original eta viewed on its
    open subset of C, p. 390.
    This is just restriction along
    the original point inclusion.
    See Federer 4.1.31(2), p. 390. *)
Definition component_patch_relative_field (i : I)
    (b : set_type (P i)) : VT :=
  eta i (@component_patch_relative_lift i b).

(** Source for [component_patch_relative_field_continuous]:
    the local fields in the
    printed union are continuous on
    their actual relative domains, p. 390.
    See Federer 4.1.31(2), p. 390. *)
Theorem component_patch_relative_field_continuous (i : I) :
  continuous (@component_patch_relative_field i).
Proof.
pose A := [the topologicalType of set_type (P i)].
have hLift : continuous (@component_patch_relative_lift i).
  apply: (@set_type_continuous_into XT (Q i) A _).
  change (continuous (fun b : A=>(set_val (set_val b) : XT))).
  move=>b; exact: (continuous_comp
    (@set_type_val_continuous CT (P i) b)
    (@set_type_val_continuous XT C (set_val b))).
have hEta := submanifold_orienting_continuous
  (submanifold_constancy_patch_orientation (laws i)).
move=>b; exact: continuous_comp (hLift b) (hEta (@component_patch_relative_lift i b)).
Qed.

(** Source for [component_patch_relative_field_unit_mass]:
    the original unit simple fields
    also have mass one, by
    1.8.1, p. 38, as used
    to compare the nonnegative coefficients
    in 4.1.31(2), p. 390. *)
Theorem component_patch_relative_field_unit_mass (i : I) b :
  VN (@component_patch_relative_field i b) = 1.
Proof.
pose q := @component_patch_relative_lift i b.
have hOrientation := submanifold_constancy_patch_orientation (laws i).
change (VN (eta i q) = 1).
rewrite (@current_simple_vector_euclidean_norm R h2 n m (eta i q)
  (fun _=>submanifold_orienting_simple hOrientation q)).
exact: submanifold_orienting_unit hOrientation q.
Qed.

Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.

(** Source for [component_patch_relative_weighted_agreement]:
    the original all-point overlap equation
    is preserved on C's relative
    point type, p. 390.
    No choice of one triple at
    each point is required.
    See Federer 4.1.31(2), p. 390. *)
Theorem component_patch_relative_weighted_agreement :
  forall (i k : I) (b : set_type (P i)) (c : set_type (P k)),
    set_val b=set_val c ->
    coefficient i*:@component_patch_relative_field i b=
      coefficient k*:@component_patch_relative_field k c.
Proof.
move=>i k b c hSame.
have hAmbient := congr1 (fun x : CT=>set_val x) hSame.
exact: (@submanifold_constancy_patch_overlap R h2 n j U hU B hBU hB T
  (set_val (base i)) (set_val (base k)) (Q i) (Q k)
  (coefficient i) (coefficient k) (eta i) (eta k) (laws i) (laws k)
  (@component_patch_relative_lift i b) (@component_patch_relative_lift k c) hAmbient).
Qed.
End ComponentPatchField.
