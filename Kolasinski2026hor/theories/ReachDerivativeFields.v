(** MK2, Corollary 3.17. Express the actual derivative
    fields using ordinary linear maps and preserve the
    regularity of each fixed directional evaluation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  NormRegularityDerivativeField NormRegularityLinearMaps SmoothDirectionalEvaluation
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousOperatorUP
  NormOperatorNormUP FiniteCoordinates EuclideanHomOperator HomSpaceTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachDerivativeDirections.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X->R) (NY : Y->R).
Hypotheses (GX : is_real_norm NX) (GY : is_real_norm NY).
Local Notation Z := (@ContinuousMultilinear.space R 1 X Y NX NY GX GY).
Local Notation ev := (@ContinuousMultilinear.evaluation R 1 X Y NX NY GX GY).
Local Notation NZ := (@ContinuousMultilinear.norm R 1 X Y NX NY GX GY).
Local Notation law := (@ContinuousMultilinear.laws R 1 X Y NX NY GX GY).
Local Notation GZ := (continuous_multilinear_norm_is_norm GY law).

Lemma mk2_class_directional_fields (A : set X) (f : X->Y) k :
  norm_class GX GY A f k.+1 ->
  exists D : X -> Hom X Y,
    (forall x, A x -> has_norm_differential NX NY A f x (D x)) /\
    (forall v, norm_class GX GY A (fun x=>D x v) k).
Proof.
move=> hF.
have [first [hC hD]] := @norm_class_derivative_field R X Y NX NY GX GY A f k hF.
exists (fun x=>@continuous_multilinear_one_operator R X Y Z NX NY ev NZ law (first x)).
split; first exact hD.
move=> w.
exact: (@norm_class_postcompose_linear R X Z Y NX NZ NY GX GZ GY A first
  (ev [ffun _ : 'I_1 => w]) k
  (@first_derivative_directional_evaluation_bound R X Y NX NY GX GY w) hC).
Qed.
End ReachDerivativeDirections.

Section ReachDerivativeOperator.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation PV := (@euclidean_inner_product R m).
Local Notation PW := (@euclidean_inner_product R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation Z := (@ContinuousMultilinear.space R 1 V W NV NW GV GW).
Local Notation ev := (@ContinuousMultilinear.evaluation R 1 V W NV NW GV GW).
Local Notation NZ := (@ContinuousMultilinear.norm R 1 V W NV NW GV GW).
Local Notation law := (@ContinuousMultilinear.laws R 1 V W NV NW GV GW).
Local Notation GZ := (continuous_multilinear_norm_is_norm GW law).
Local Notation op := (@continuous_multilinear_one_evaluation R V W Z NV NW ev NZ law).

Lemma mk2_graph_operator_derivative_field (A : set V) (f : V->W) k :
  norm_class GV GW A f k.+1 ->
  exists D : V -> H, norm_class GV GH A D k /\
    forall x, A x -> has_norm_differential NV NW A f x (D x).
Proof.
move=> hF.
have [first [hC hD]] := @norm_class_derivative_field R V W NV NW GV GW A f k hF.
have hB : norm_bounded_linear NZ NH op.
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r.
  have hNorm := @continuous_multilinear_one_norm_laws R V W Z NV NW ev NZ law z.
  exact (@hom_operator_norm_least R V W PV PW hV hW m
    (@coordinate_basis R m) (@coordinate_basisP R m) (op z) (NZ z)
    (norm_operator_nonnegative hNorm) (norm_operator_bound hNorm)).
exists (fun x=>op (first x)); split; last exact hD.
exact: (@norm_class_postcompose_linear R V Z H NV NZ NH GV GZ GH
  A first op k hB hC).
Qed.
End ReachDerivativeOperator.
