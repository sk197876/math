(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The two radial vectors in the horizontal first variation. *)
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
From OpenAI2026aer Require Import BaseDistance TiltSpectrum.

From Federer Require Import AdjointLaws HomSpaceTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialLift.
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
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation J := (Hom E (Hom E E)).
Local Notation hb := (inner_bilinear hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Variables (Xi : E -> J) (Z : E -> E).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Local Notation lift := (@aer_lift R n S Xi Z).
Local Notation j := (@aer_lift R n S Xi u).
Variable x : X.
Hypothesis ux : U x.
Local Notation y := (P x).
Local Notation sy := (aer_tube_range tube ux).
Local Notation wy := (aer_distance_domain dist ux).
Local Notation Q := (@aer_tangent_plane R n m S y surface sy).
Local Notation dz := (x-y).

(** Source for [aer_lift_shape_value]: blueprint lt:new-lift,
    eq:lt:lift:scalar. *)
Lemma aer_lift_shape_value (b : E -> E -> E) (A : Hom E E) (f : E -> E) :
  @is_local_second_fundamental_form R n S y b ->
  (forall v w, B (A v) w = B (b (tau y v) (tau y w)) dz) ->
  @aer_lift R n S Xi f x = (Id-A) (f y).
Proof.
move=> form pair; apply: (inner_vectors_ext hB)=> w.
by rewrite !(inner_symmetric hB w) aer_lift_pairing (@tensor y sy b form) (linB (hom_eval_linear _))
  hom_of_linearE (bilBl hb) pair.
Qed.

(** Source for [aer_radial_lift_value]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_radial_lift_value : lift x = rho y *: j x.
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [L [_ _ _ pair _]]] := @aer_nearest_differential R n m S U k tube x ux (F x)
  (norm_class_one_differential dp ux) b form.
by rewrite (aer_lift_shape_value Z form pair) (aer_lift_shape_value u form pair)
  (zrad sy wy) (linZ (hom_linear (Id-A))).
Qed.

(** Source for [aer_radial_lift_identity]: blueprint in:frequency,
    eq:in:horizontalidentity. The factor rho also gives the
    identity on the central fibre. *)
Theorem aer_radial_lift_identity (T : G) :
  B (lift x) (set_val T (v x)) =
    rho y - rho y*aer_tilt_form T (v x) (j x).
Proof.
rewrite aer_radial_lift_value (inner_scalel hB) (inner_symmetric hB (j x))
  aer_tilt_formE.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [L [toS fixed sym pair [_ small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have tangent := aer_distance_tangent dist sy wy.
have [_ _ eqn] := @aer_radial_horizontal R n m A L inv inv' Q toS fixed sym _ tangent.
rewrite formula hom_compE tangent (aer_lift_shape_value u form pair) eqn.
case: (aer_distance_unit dist sy wy)=> [[-> _]|[_ ->]]; ring.
Qed.
(** Source for [aer_lifted_stress]: blueprint in:frequency,
    eq:in:radialreplacement. *)
Theorem aer_lifted_stress (T : G) :
  (aer_tilt_form T (v x) (j x)-aer_radial_defect T (v x))^+2 <=
    aer_radial_defect T (v x) * ((3*k)^+2 * m%:R * (N dz)^+2).
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [L [toS fixed sym pair [curvature small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have tangent := aer_distance_tangent dist sy wy.
have diff := @aer_stress_difference R n m A L small inv inv' Q toS fixed sym T _
  tangent (aer_base_unit dist sy wy).
rewrite formula hom_compE tangent (aer_lift_shape_value u form pair).
apply: (le_trans diff).
apply: (ler_wpM2l (andP (aer_radial_defect_bounds T _)).1).
have [/andP[_ ck] _] := aer_tube_form_norm tube ux form.
have upper := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck).
have a0 : 0 <= ON A := hom_operator_norm_nonnegative _ _ _ _.
have sq := lerXn2r 2 a0 (le_trans a0 upper) upper.
have /andP[lo hi] := (aer_tilt_trace_square Q T).1.
rewrite exprMn.
apply: (le_trans (ler_pM lo (mulr_ge0 (sqr_ge0 _) (sqr_ge0 _)) hi
  (ler_wpM2l (sqr_ge0 3) sq))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End RadialLift.
