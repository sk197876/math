(** Federer (1969), 4.1.31, pp.389–390:
    an orienting field restricts to every
    ambient open subpatch. The original
    tangent cone is unchanged by that
    neighbourhood restriction. No extension of
    the field outside its manifold is made. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import IsotropyGroupTopology NormBoundedLinearTopology
  ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  NormOpenTopology InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms TangentConeLocal
  SubmanifoldOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationOpenRestriction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variables B W : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation BWT := [the topologicalType of set_type ((B `&` W) : set XT)].
Variable zeta : BT -> VT.

(** Source for [submanifold_orientation_patch_inclusion]: the
    literal inclusion from B intersect W
    into B, retaining every original point.
    See Federer 4.1.31, pp. 389–390. *)
Definition submanifold_orientation_patch_inclusion (b : BWT) : BT :=
  exist _ (set_val b) (mem_set (set_valP b).1).

(** Source for [submanifold_orientation_patch_inclusion_continuous]:
    the original inclusion of the two
    relative point spaces is continuous.
    See Federer 4.1.31, pp. 389–390. *)
Lemma submanifold_orientation_patch_inclusion_continuous :
  continuous submanifold_orientation_patch_inclusion.
Proof.
apply: ((@continuousP BWT BT submanifold_orientation_patch_inclusion).2)=> A [O hO <-].
change (@open BWT (set_val @^-1` O)).
exact: ((@continuousP BWT XT set_val).1
  (@set_type_val_continuous XT (B `&` W)) O hO).
Qed.

(** Source for [submanifold_orientation_restriction]: the
    restriction of the original orienting field
    to its exact open subpatch.
    See Federer 4.1.31, pp. 389–390. *)
Definition submanifold_orientation_restriction : BWT -> VT :=
  fun b => zeta (submanifold_orientation_patch_inclusion b).

(** Source for [submanifold_orientation_restriction_laws]: the
    four orienting-field laws hold on the
    original open subpatch, using the unchanged
    tangent cone at each of its points.
    See Federer 4.1.31, pp. 389–390. *)
Theorem submanifold_orientation_restriction_laws :
  @open XT W -> @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orienting_field R h2 n m (B `&` W)
    submanifold_orientation_restriction.
Proof.
move=> hW hZeta; constructor.
- move=> b; exact (@continuous_comp BWT BT VT
    submanifold_orientation_patch_inclusion zeta b
    (@submanifold_orientation_patch_inclusion_continuous b)
    (@submanifold_orienting_continuous R h2 n m B zeta hZeta
      (submanifold_orientation_patch_inclusion b))).
- move=> b; exact: (submanifold_orienting_simple hZeta _).
- move=> b; exact: (submanifold_orienting_unit hZeta _).
- move=> b.
  have hInterior : norm_domain_interior NX W (set_val b).
    apply: (@norm_domain_interior_neighbourhood R X NX hNX W (set_val b)).2.
    exact: (open_nbhs_nbhs (conj hW (set_valP b).2)).
  rewrite (@norm_tangent_open_restriction R X NX B W (set_val b) hInterior).
  exact: (submanifold_orienting_tangent hZeta (submanifold_orientation_patch_inclusion b)).
Qed.
End OrientationOpenRestriction.
