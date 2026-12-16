(** OpenAI (2026), Proposition 7.4. A local change of parameters *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
From Federer Require Import OrthogonalInjectionSpaces.
From OpenAI2026aer Require Import InwardSecondOrder.
From Federer Require Import CriticalManifoldClassLaws RelativeClassUP.
From OpenAI2026aer Require Import TangentRegularity VariationContinuity
  InwardAcceleration InwardGauss InwardSecondProjection.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearBilinearLift
  NormRegularityDerivativeField.
From Federer Require Import NormDifferentialConvexBound NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialChain NormHigherCurveDerivativeUP.
From Federer Require Import NormDiffeomorphismUP NormDiffeomorphismSourceRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartComposition.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation H1 := (Hom V V).
Local Notation OV := (@euclidean_operator_norm R n n).
Local Notation G1 := (@euclidean_operator_norm_is_norm R n n).
Local Notation B0 := (@euclidean_inner_product R m).

Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (j : nat).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi j.


(** Source for [aer_inward_coordinate_order]: blueprint ce:weights. *)
Lemma aer_inward_coordinate_order k :
  (k <= j)%N -> is_norm_coordinate_system GV GN S W A phi psi k.
Proof.
move=> kj; constructor.
- exact (norm_class_lower kj (norm_coordinate_class_forward chart)).
- exact (norm_class_lower kj (norm_coordinate_class_backward chart)).
- by move=> y wy; exact (norm_coordinate_forward_range chart wy).
- exact (norm_coordinate_image chart).
by move=> x ax; exact (norm_coordinate_cancel chart ax).
Qed.

Variables (U D : set X) (e i : E -> E).
Hypotheses (inv : is_norm_diffeomorphism GN GN U D e i j) (sub : D `<=` A).
Local Notation W0 := (W `&` (phi @^-1` D)).
Local Notation f := (fun x => psi (e x)).
Local Notation g := (fun y => i (phi y)).

(** Source for [aer_inward_chart_composition]: blueprint ce:weights.
    We keep the original surface. The ambient domain is cut down
    by the condition that the old coordinate belong to the image
    of the change of parameters. *)
Theorem aer_inward_chart_composition :
  is_norm_coordinate_system GV GN S W0 U g f j.
Proof.
have into x (ux : U x) := @sub _ (norm_diffeomorphism_maps inv ux).
constructor.
- exact (norm_class_composition (norm_coordinate_class_forward chart)
    (norm_diffeomorphism_inverse_class inv)).
- exact (norm_class_compose_on into (norm_diffeomorphism_forward_class inv)
    (norm_coordinate_class_backward chart)).
- by move=> y [_ dy]; exact (norm_diffeomorphism_inverse_maps inv dy).
- apply/seteqP; split.
  + move=> _ [x ux <-].
    have [sy wy] := norm_coordinate_backward_membership chart (into _ ux).
    split=> //; split=> //.
    rewrite /preimage /= (norm_coordinate_cancel chart (into _ ux)).
    exact (norm_diffeomorphism_maps inv ux).
  move=> y [sy [wy dy]]; exists (i (phi y)); first exact (norm_diffeomorphism_inverse_maps inv dy).
  by rewrite (norm_diffeomorphism_right_inverse inv dy) (norm_coordinate_base_inverse chart sy wy).
move=> x ux.
by rewrite (norm_coordinate_cancel chart (into _ ux)) (norm_diffeomorphism_left_inverse inv ux).
Qed.

(** Source for [aer_inward_chart_origin]: blueprint ce:weights.
    The exponential change of parameters has differential the
    identity at the origin. Hence it preserves the prescribed
    isometric differential there. *)
Theorem aer_inward_chart_origin (L : H) :
  U 0 -> e 0 = 0 ->
  has_norm_differential N N U e 0 (hom_of_linear (linear_id E)) ->
  has_norm_differential N NV A psi 0 L ->
  f 0 = psi 0 /\ has_norm_differential N NV U f 0 L.
Proof.
move=> u0 e0 de df; split; first by rewrite e0.
have at0 : has_norm_differential N NV A psi (e 0) L by rewrite e0.
have same : hom_comp L (hom_of_linear (linear_id E)) = L by apply: hom_ext.
have d := @norm_differential_compose_on R E E V N N NV GN GN GV U A e psi 0 _ L
  (fun _ ux => @sub _ (norm_diffeomorphism_maps inv ux)) de at0.
by rewrite same in d.
Qed.
End InwardChartComposition.
