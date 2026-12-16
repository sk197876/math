(** Menne (2012), proof of 5.7(7), pp. 30–31.
    The approximate Jacobian of the coordinate projection
    on the rectifiable source is the bundle Jacobian used
    to define the measure nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps InnerMetric InnerNorm
  HilbertFormCompactness
  FiniteCoordinates TensorUP Hom ExteriorGrading ExteriorMaps ExteriorNorm FiniteExteriorPowers ExteriorMapNormContinuity
  ExteriorFrameUnitNorm InnerExteriorPositivity AssociatedSubspace SimpleElementary SimpleProducts
  TopExteriorNorm EuclideanLinearJacobian EuclideanProjectionSpace EuclideanProjectionMetric
  OrthogonalProjectionConstants FiniteSpans NormMetric RectifiableProjectionJacobian
  MeasureUP MeasureRestriction MeasureApproximateTangentUP MeasureApproximateJacobian
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardJacobians
  AllardProjectionFormula AllardRectifiableVarifolds.
From Menne2012 Require Import DefectProjectionJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectApproximateJacobian.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space P).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation h2 := (euclidean_two_nonzero R).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation L := (hom_of_linear (euclidean_projection_linear p)).

Theorem menne_defect_approximate_projection_jacobian (mu : set X -> \bar R)
    (A : set X) (x : X) (S : GA) :
  is_measure mu -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict mu A)) x S ->
  partial_function_graph
    (measure_approximate_jacobian (measure_restrict mu A) m m
      (partial_function_source_restrict A (partial_function_total (euclidean_projection_linear p))))
    x (menne_defect_bundle_jacobian L ((x, S) : GB)).
Proof.
move=> measure_mu /approximate_tangent_planeE tangent.
have [u [s [orth_u S_frame isometry_s values_s _]]] :=
  orthogonal_projector_frame_map (projection_grassmannP S).
pose xi := e_lambda u (ord_tuple m).
have simple_xi : simple xi := product_simple u.
have unit_xi : exterior_norm h2 P xi = 1 := orthonormal_product_unit_norm h2 P orth_u.
have nonzero_xi : xi != 0 by rewrite -(exterior_norm_eq0 h2 P) unit_xi oner_eq0.
have oriented :
    measure_approximate_tangent_cone (inner_norm_real_norm P) (measure_restrict mu A) m x =
      [set v | FedererSimple.T xi v].
  rewrite tangent S_frame; apply/seteqP; split=> v hv.
  - apply/(@product_associated_space R h2 E m u nonzero_xi v).
    exact: (@frame_projector_image R E (@euclidean_inner_product R n) P m u v orth_u).1 hv.
  - apply/(@frame_projector_image R E (@euclidean_inner_product R n) P m u v orth_u).
    exact: (@product_associated_space R h2 E m u nonzero_xi v).1 hv.
have h := @projection_jacobian_on_oriented_tangent R m n mu A x xi p
  measure_mu simple_xi unit_xi oriented.
have value : projection_norm h2 xi p = menne_defect_bundle_jacobian L ((x, S) : GB).
  rewrite /menne_defect_bundle_jacobian /= S_frame (jacobian_frame_projector_factor L isometry_s values_s).
  pose top := e_lambda (@coordinate_basis R m) (ord_tuple m).
  have unit_top : exterior_norm h2 Q top = 1 := euclidean_top_product_unit_norm h2 m.
  rewrite /euclidean_linear_jacobian.
  rewrite (top_exterior_operator_unit_value Q (@coordinate_basisP R m)
    (hom_as_linear (hom_comp L (hom_of_linear s))) unit_top).
  rewrite /xi projection_norm_e_lambda /top exterior_power_map_e_lambda.
  congr (exterior_norm _ _ (e_lambda _ _)).
  apply: funext=> i.
  change (euclidean_projection_linear p (u i) = L (s (@coordinate_basis R m i))).
  by rewrite values_s.
by rewrite -value.
Qed.

End DefectApproximateJacobian.
