(** Federer (1969), 4.1.31(2), p. 390:
    the class of local triples (Q,p,eta)
    on a component and the original
    support exclusion are specified independently
    of choosing any global field.
    Support exclusion at each component point
    uses the actual oriented Hausdorff current
    on an original open neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationOpenRestriction SubmanifoldConstancyPatchUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentConstancySpecification.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables B C : set X.
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.

(** Source for [submanifold_component_patch]: the class
    of all local triples considered in
    4.1.31(2), p. 390. Retain
    a point of C witnessing that
    the triple belongs to this component.
    This independent record asserts no
    existence or choice of a triple. *)
Record submanifold_component_patch : Type := {
  (** Source for [component_patch_base]: the original
      component point through which the local
      triple is obtained, p. 390.
    See Federer 4.1.31(2), p. 390. *)
  component_patch_base : CT;
  (** Source for [component_patch_carrier]: the connected
      relatively open local Q, p. 390.
    See Federer 4.1.31(2), p. 390. *)
  component_patch_carrier : set X;
  (** Source for [component_patch_coefficient]: the original
      nonnegative real p, p. 390.
    See Federer 4.1.31(2), p. 390. *)
  component_patch_coefficient : R;
  (** Source for [component_patch_field]: the original
      orienting field on exactly Q, p. 390.
    See Federer 4.1.31(2), p. 390. *)
  component_patch_field :
    set_type (component_patch_carrier : set XT) -> VT;
  (** Source for [component_patch_laws]: the independent
      original all-test constancy comparison,
      including its neighbourhood and local
      orientation current, p. 390.
    See Federer 4.1.31(2), p. 390. *)
  component_patch_laws :
    @is_submanifold_constancy_patch R h2 n j U hU B T
      (set_val component_patch_base) component_patch_carrier
      component_patch_coefficient component_patch_field
}.
End ComponentConstancySpecification.

Section OrientedCurrentGermSpecification.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable C : set X.
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable zeta : CT -> VT.
Variable T : @current_space R h2 n U hU m.

(** Source for [is_submanifold_oriented_current_germ]:
    the support condition in 4.1.31(2),
    p. 389, proved by the local
    comparisons on p. 390: at each
    point of C, T and r times
    the oriented Hausdorff current agree
    on an open neighbourhood. Each
    comparison retains every original test
    on that neighbourhood. Whole-U compact
    Hausdorff finiteness of C is not
    part of the specification. *)
Definition is_submanifold_oriented_current_germ (r : R) : Prop :=
  forall b : CT, exists O : set X,
    exists hO : forall x, O x -> norm_domain_interior NX O x,
    exists hOU : O `<=` U,
      @open XT O /\ O (set_val b) /\
      exists P : @current_space R h2 n O hO m,
        @is_submanifold_orientation_current R h2 n m O hO (C `&` O)
          (@submanifold_orientation_restriction R h2 n m C O zeta) P /\
        @current_open_restriction R h2 n m O U hO hU hOU T=r*:P.
End OrientedCurrentGermSpecification.
