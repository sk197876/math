(** Kolasiński, Lemma 10.5, equation (jc:smallness).
    The Hessian bound controls the actual gradient on a convex
    comparison ball. Convert the gradient to the Hilbert norm used
    in the elliptic estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanHomOperator EuclideanHomCompositionBound Hom HomSpaceTopology InnerNorm InnerConvex
  HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations NormRegularityLinearMaps NormDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearOne NormOperatorNormUP NormHigherDifferentialFirst
  RegularityStatement RegularityJetPartials RegularityJetBounds CurrentMapDifferential
  FiniteCoordinates.
From MK2 Require Import ReachDerivativeFields.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetGradientLipschitz.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Variables (U K : set X) (v : X -> Y).
Local Notation jet := (@regularity_jet R m Y _ JP U v).
Local Notation D := (@current_map_differential R m l U v).
Local Notation op := (@euclidean_operator_norm R m l).
Local Notation E := (continuous_multilinear_one_evaluation (laws 1%N)).

Theorem mk2_10_5_hilbert_gradient_bound_of_hessian (alpha : R) :
  norm_class GX GY U v 2%N -> K `<=` U -> is_inner_convex K -> 0 <= alpha ->
  (forall z, K z -> ZN 2%N (jet 2%N z) <= alpha) ->
  forall x y, K x -> K y ->
    op (D x-D y) <= alpha*NX (x-y) /\
    NH (D x-D y) <= (Num.sqrt m%:R*alpha)*NX (x-y).
Proof.
move=> smooth included convex alpha0 bound x y Kx Ky.
have E_value z : U z -> D z = E (jet 1%N z).
  move=> Uz; apply: current_map_differential_unique.
  exact: ((@norm_higher_differential_first R X Y NX NY GX GY
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => laws j) U v z _).1
      (regularity_jet_actual (norm_class_lower (isT : (1 <= 2)%N) smooth) Uz)).
have slope := @regularity_jet_lipschitz R X Y NX NY GX GY U v K 2%N 1%N alpha
  smooth (isT : (1 < 2)%N) included convex alpha0 bound x y Kx Ky.
have measured : op (D x-D y) <= alpha*NX (x-y).
  have linear_difference := linearB (hom_as_linear E) (jet 1%N x) (jet 1%N y).
  rewrite !hom_as_linearE in linear_difference.
  rewrite (E_value x (included x Kx)) (E_value y (included y Ky)) -linear_difference.
  apply: le_trans _ slope.
  move: (continuous_multilinear_one_norm_laws (laws 1%N) (jet 1%N x-jet 1%N y))=> h.
  apply: (@hom_operator_norm_least R X Y _ _ IP JP m (@coordinate_basis R m) (@coordinate_basisP R m)).
  - exact: norm_operator_nonnegative h.
  exact: norm_operator_bound h.
split; first exact measured.
apply: le_trans (euclidean_hilbert_le_dimension_operator_norm _) _.
rewrite -mulrA.
exact (@ler_wpM2l R (Num.sqrt m%:R) (sqrtr_ge0 _) _ _ measured).
Qed.


Lemma mk2_10_5_hilbert_gradient_class j :
  norm_class GX GY U v j.+1 ->
  norm_class GX (inner_norm_real_norm (@euclidean_hom_inner_productP R m l)) U D j.
Proof.
move=> smooth.
have [Dv [class_Dv actual_Dv]] := @mk2_graph_operator_derivative_field R m l U v j smooth.
pose Id := @HomMap R (Hom X Y) (Hom X Y) idfun (introT (asboolP _) (fun _ _ _ => erefl)).
have bounded : norm_bounded_linear op NH Id.
  exists (Num.sqrt m%:R); split; first exact: sqrtr_ge0.
  exact: euclidean_hilbert_le_dimension_operator_norm.
have class_H := @norm_class_postcompose_linear R X (Hom X Y) (Hom X Y) NX op NH GX
  (@euclidean_operator_norm_is_norm R m l) (inner_norm_real_norm (@euclidean_hom_inner_productP R m l))
  U Dv Id j bounded class_Dv.
apply: norm_class_domain_agreement _ class_H=> x Ux.
symmetry; exact: (current_map_differential_unique (actual_Dv x Ux)).
Qed.

End DecayJetGradientLipschitz.
