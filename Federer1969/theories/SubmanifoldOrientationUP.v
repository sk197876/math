(** Federer (1969), 4.1.31, p. 389:
    an orienting m-vectorfield is continuous
    on the original submanifold B,
    simple and of Euclidean length one,
    and has the original tangent plane
    as its associated subspace. Orientability
    is existence of such a field
    in the printed positive-degree range. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace CurrentCoefficientNorms
  TangentConeUP EuclideanSubmanifoldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationSpecification.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [is_submanifold_orienting_field]: the four
    original field clauses in 4.1.31,
    p. 389. The field's domain is
    exactly B, so arbitrary values outside
    B cannot create extra orientations. The
    independent specification chooses neither a
    chart nor a field. *)
Record is_submanifold_orienting_field
    (zeta : BT -> real_norm_metric_space hVN) : Prop := {
  (** Source: the field is continuous on B,
      Federer 4.1.31, p. 389. The finite
      coefficient norm supplies its original topology. *)
  submanifold_orienting_continuous : continuous zeta;
  (** Source: every value is a simple m-vector,
      Federer 4.1.31, p. 389. *)
  submanifold_orienting_simple : forall b, simple (zeta b);
  (** Source: every value has Euclidean length one,
      Federer 4.1.31, p. 389. *)
  submanifold_orienting_unit : forall b, EN (zeta b) = 1;
  (** Source: Tan(B,b) is associated with the value,
      Federer 4.1.31, p. 389. *)
  submanifold_orienting_tangent : forall b,
    norm_tangent_cone NX B (set_val b) = [set v | FedererSimple.T (zeta b) v]
}.

(** Source for [is_orientable_euclidean_submanifold]:
    the opening definition in 4.1.31,
    p. 389, with its printed m>0
    and class-one submanifold context. Existence
    remains a proposition; no chosen global
    chart or construction defines orientability. *)
Definition is_orientable_euclidean_submanifold : Prop :=
  (0<m)%N /\ @is_euclidean_submanifold R n m 1 B /\
  exists zeta : BT -> real_norm_metric_space hVN,
    is_submanifold_orienting_field zeta.
End OrientationSpecification.
