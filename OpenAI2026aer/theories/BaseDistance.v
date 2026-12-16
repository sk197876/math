(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    The radial data used by the normal and horizontal tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests.
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.
From OpenAI2026aer Require Import RadialProjection RadialField RadialShape WeightIdentity TubeTilt.
From OpenAI2026aer Require Import ProjectedRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BaseDistance.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable U : set X.
Variable m : nat.
Local Notation G := (projection_grassmann R n m).
Variable S : set X.
Variable k : R.
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan := (norm_tangent_cone N S).
Variables (W : set X) (s rho : X -> R) (u : X -> E).

(** Source for [aer_base_distance]: blueprint in:new-variables.
    The squared distance has an ambient extension s. The radial
    direction on the reference surface is u. *)
Record aer_base_distance : Prop := {
  (** Source for [aer_distance_domain]: blueprint st:setting. *)
  aer_distance_domain : forall x, U x -> W (P x);
  (** Source for [aer_distance_square]: blueprint in:new-variables. *)
  aer_distance_square : forall y, S y -> W y -> s y = (rho y)^+2;
  (** Source for [aer_distance_tangent]: blueprint in:new-variables. *)
  aer_distance_tangent : forall y, S y -> W y -> tau y (u y) = u y;
  (** Source for [aer_distance_unit]: blueprint in:frequency,
      eq:in:horizontalidentity, Gauss' lemma. *)
  aer_distance_unit : forall y, S y -> W y ->
    (rho y = 0 /\ u y = 0) \/ (0 < rho y /\ N (u y) = 1);
  (** Source for [aer_distance_differential]: blueprint in:frequency,
      preceding eq:in:horizontalidentity. *)
  aer_distance_differential : exists Ds : E -> H, is_norm_class_one_field N abs W s Ds /\
    forall y w, S y -> W y -> Tan y w -> Ds y w = 2*rho y*B (u y) w
}.

Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : aer_base_distance).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).

(** Source for [aer_base_radius]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_base_radius : @aer_squared_radius R n U t bdist v.
Proof.
have [Ds [field ds]] := aer_distance_differential dist.
exact: (aer_projected_radius tube dp (aer_distance_domain dist)
  (aer_distance_square dist) field ds).
Qed.

(** Source for [aer_base_unit]: blueprint in:new-variables. *)
Lemma aer_base_unit y : S y -> W y -> u y = 0 \/ N (u y) = 1.
Proof.
move=> sy wy; have [[_ zero]|[_ one]] := aer_distance_unit dist sy wy; by [left|right].
Qed.

(** Source for [aer_base_factor]: blueprint in:new-variables,
    eq:in:weightcomparison. *)
Lemma aer_base_factor x (ux : U x) (T : G) :
  1-aer_radial_factor T (v x) <= aer_tilt (aer_tangent_plane surface (aer_tube_range tube ux)) T /\
  1-aer_radial_factor T (v x) <= 4*aer_radial_defect T (v x).
Proof.
exact: (aer_projected_factor tube dp (aer_distance_domain dist)
  (aer_distance_tangent dist) aer_base_unit ux T).
Qed.
End BaseDistance.
