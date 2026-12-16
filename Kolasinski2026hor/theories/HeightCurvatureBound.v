(** MK2, Remark 4.1. The curvature bound is the supremum
    of the unit-direction evaluations of the actual relative
    derivative of the tangent projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  NormRegularity NormClassOneUP NormDifferentialUP TangentConeUP EuclideanSubmanifoldUP
  PartialFunctionUP RelativeClassUP RelativeDifferential RelativeDifferentialUP RelativeDifferentialRestriction.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCurvatureBound.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M x := (norm_tangent_cone N M x).

Definition mk2_height_tangent_projector_differential (M : set X) :=
  @relative_norm_differential R X H N ON GN GO M M (tau M).

Lemma mk2_height_tangent_projector_differential_exists (M : set X) x :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  partial_function_domain (mk2_height_tangent_projector_differential M) x.
Proof.
move=> hM hx.
have [U [F [hxU [hFC hEq]]]] := @allard_finite_tangent_projector_class_one R n m M hM x hx.
have [D hD] := (@norm_class_firstP R X H N ON GN GO U F).1 hFC.
have hDf := norm_class_one_differential hD hxU.
have [L hL] := @tangent_differential_restriction_exists R X H N M x (D x).
exists L; apply/(@relative_norm_differential_graph R X H N ON GN GO M M (tau M) x L).
split; first exact: subset_closure hx.
by exists U,F,(D x).
Qed.

Definition mk2_height_curvature_bound (M : set X) : \bar R :=
  ereal_sup [set r | r=0%E \/
    exists (x u v:X) (D:partial_function X H) (L:H),
      M x /\ Tan M x u /\ N u = 1 /\ N v = 1 /\
      partial_function_graph (mk2_height_tangent_projector_differential M) x D /\
      partial_function_graph D u L /\ r=(N (L v))%:E].

Lemma mk2_height_curvature_unit_bound (M : set X) (x u v : X) (D : partial_function X H) (L : H) :
  M x -> Tan M x u -> N u = 1 -> N v = 1 ->
  partial_function_graph (mk2_height_tangent_projector_differential M) x D ->
  partial_function_graph D u L -> ((N (L v))%:E<=mk2_height_curvature_bound M)%E.
Proof.
move=> hx hu huN hvN hD hL.
apply: ereal_sup_ubound; right.
by exists x,u,v,D,L; do 6 (split=> //).
Qed.
Lemma mk2_height_curvature_nonnegative (M : set X) : (0<=mk2_height_curvature_bound M)%E.
Proof. apply: ereal_sup_ubound; by left. Qed.

Definition mk2_4_1_height_setup (M : set X) :=
  @is_euclidean_submanifold R n m 2 M /\ (mk2_height_curvature_bound M < +oo)%E.
End HeightCurvatureBound.
