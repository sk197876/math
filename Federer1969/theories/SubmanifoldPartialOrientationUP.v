(** Federer (1969), 4.1.31, p. 390:
    a partial vector field restricted
    to the original manifold orients it
    precisely when its complete graph is
    that of a continuous unit simple
    tangent field. This independent specification
    chooses no replacement conull domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms SubmanifoldOrientationUP
  PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_partial_submanifold_orienting_field]:
    the literal orientation restriction in
    the integration-representability postscript of
    4.1.31, p. 390. Every original
    carrier point belongs to the domain;
    graph equality retains the original values. *)
Definition is_partial_submanifold_orienting_field
    (R : realType) (h2 : (1 + 1 : R) != 0) n m
    (C : set (R_n R n))
    (v : partial_function
      (set_type (C : set (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))))
      (exterior_power (R_n R n) m)) : Prop :=
  exists zeta : set_type (C : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m),
    @is_submanifold_orienting_field R h2 n m C zeta /\
    forall b a, partial_function_graph v b a <-> a = zeta b.

(** Source for [partial_submanifold_orientation_everywhere_defined]:
    the original restricted orientation is
    defined at EVERY manifold point,
    as asserted in 4.1.31, p. 390.
    A merely almost-everywhere field does
    not meet this domain specification. *)
Theorem partial_submanifold_orientation_everywhere_defined
    (R : realType) (h2 : (1 + 1 : R) != 0) n m
    (C : set (R_n R n))
    (v : partial_function
      (set_type (C : set (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))))
      (exterior_power (R_n R n) m)) :
  @is_partial_submanifold_orienting_field R h2 n m C v ->
  forall b, partial_function_domain v b.
Proof.
move=> [zeta [_ hGraph]] b.
exists (zeta b); exact: (hGraph b (zeta b)).2 (erefl _).
Qed.
