(** MK2, proof of Lemma 9.13. The Jacobian of the
    comparison graph chart is the area integrand from 7.2
    evaluated at the differential of the graphing function.
    An orthogonal change of ambient coordinates preserves
    the relevant exterior norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP FiniteCoordinates
  EuclideanLinearMaps EuclideanBlockLinearMaps OrthogonalMaps
  FiniteExteriorPowers ExteriorMaps ExteriorMapScaling ExteriorFrameUnitNorm ExteriorNorm ExteriorNormNaturality
  EuclideanLinearJacobian EuclideanTopExteriorVolume Jacobian JacobianUP EuclideanJacobianMeasurable
  PartialFunctionUP PartialFunctionPostcomposition.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonJacobian.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation h2 := (euclidean_two_nonzero R).

Lemma mk2_9_13_comparison_jacobian_orthogonal_image (F : Hom (E (k+l)) (E n))
    (J : Hom (E k) (E (k+l))) :
  is_orthogonal_map (P (k+l)) (P n) (hom_as_linear F) ->
  euclidean_linear_jacobian k (hom_comp F J) = euclidean_linear_jacobian k J.
Proof.
move=> is_F.
pose xi := e_lambda (@coordinate_basis R k) (ord_tuple k).
have unit_xi : exterior_norm h2 (IP k) xi = 1 := euclidean_top_product_unit_norm h2 k.
have left := euclidean_top_exterior_volume_scale (hom_comp F J) xi.
have right := euclidean_top_exterior_volume_scale J xi.
have composition : hom_as_linear (hom_comp F J) =1 linear_comp (hom_as_linear F) (hom_as_linear J).
  by move=> x.
rewrite unit_xi mulr1 in left.
rewrite unit_xi mulr1 in right.
rewrite -left -right (exterior_power_map_ext composition xi) -exterior_power_map_composition.
exact: (exterior_norm_orthogonal_natural h2 (IP (k+l)) (IP n) is_F).
Qed.

Theorem mk2_9_13_comparison_graph_jacobian (F : Hom (E (k+l)) (E n))
    (w : E k -> E n) (x : E k) (D : Hom (E k) (E l)) :
  is_orthogonal_map (P (k+l)) (P n) (hom_as_linear F) ->
  has_norm_differential (N k) (N n) setT w x
    (hom_comp F (@euclidean_first_injection_map R k l +
      hom_comp (@euclidean_last_injection_map R k l) D)) ->
  partial_function_graph (extended_euclidean_jacobian w) x (mk2_7_2_area_integrand D)%:E.
Proof.
move=> is_F derivative.
rewrite /extended_euclidean_jacobian.
exists (mk2_7_2_area_integrand D); split; last reflexivity.
apply: (euclidean_jacobian_graph k setT w x _).2.
eexists; split; first exact: derivative.
by rewrite mk2_9_13_comparison_jacobian_orthogonal_image // -mk2_7_3_area_graph_jacobian.
Qed.

End DecayComparisonJacobian.
