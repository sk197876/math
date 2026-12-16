(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Differentiate the squared distance on the reference surface
    after nearest point projection. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedRadius.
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
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.

(** Source for [aer_nearest_symmetric]: blueprint lt:new-nearest,
    item:lt:np:differential. The inverse shape operator commutes
    with the tangent projection. *)
Lemma aer_nearest_symmetric x : U x ->
  forall u w, B (F x u) w = B u (F x w).
Proof.
move=> ux u w.
have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (P x) surface sy.
have [A [L [toS fixed sym pair [_ small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
pose Q := @aer_tangent_plane R n m S (P x) surface sy.
have [ls comm _] := @aer_shape_inverse_structure R n m Q A toS fixed sym L inv inv'.
have pr := projection_grassmannP Q.
rewrite formula !hom_compE ls.
change (B (set_val Q u) (L w) = B u (L (set_val Q w))).
by rewrite (orthogonal_projector_symmetric pr) comm.
Qed.

Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (pw : forall x, U x -> W (P x))
  (square : forall y, S y -> W y -> s y = (rho y)^+2)
  (tang : forall y, S y -> W y -> tau y (u y) = u y)
  (unit : forall y, S y -> W y -> u y = 0 \/ N (u y) = 1).
Local Notation t := (fun x : X => s (P x)).
Local Notation r := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).

(** Source for [aer_projected_radius]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. Only the tangential
    differential of the extension s occurs in the formula. *)
Theorem aer_projected_radius (Ds : E -> H) :
  is_norm_class_one_field N abs W s Ds ->
  (forall y w, S y -> W y -> Tan y w -> Ds y w = 2*rho y*B (u y) w) ->
  @aer_squared_radius R n U t r v.
Proof.
move=> ss ds; split.
- move=> x ux; exact: (square (aer_tube_range tube ux) (pw ux)).
have cs := (@norm_class_firstP R E R^o N abs GN GA W s).2 (ex_intro _ _ ss).
have ct := @norm_class_compose_on R E E R^o N N abs GN GN GA U W P s 1%N pw
  (aer_nearest_class_one tube).1 cs.
have [Dt dt] := (@norm_class_firstP R E R^o N abs GN GA U t).1 ct.
exists Dt; split=> // x w ux.
have diff := norm_class_one_differential dp ux.
have rule := @norm_differential_compose_on R E E R^o N N abs GN GN GA U W P s
  x (F x) (Ds (P x)) pw diff (norm_class_one_differential ss (pw ux)).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dt ux) rule) hom_compE.
by rewrite (ds _ _ (aer_tube_range tube ux) (pw ux)
  (@aer_nearest_tangent R n m S U k tube x _ diff w)) (aer_nearest_symmetric ux).
Qed.
(** Source for [aer_projected_horizontal]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_projected_horizontal x : U x -> tau (P x) (v x) = v x.
Proof.
move=> ux; apply: (height_projector_fixed surface (aer_tube_range tube ux)).
exact: (aer_nearest_tangent tube (norm_class_one_differential dp ux)).
Qed.

Variable x : X.
Hypothesis ux : U x.
Local Notation sy := (aer_tube_range tube ux).
Local Notation Q := (@aer_tangent_plane R n m S (P x) surface sy).

(** Source for [aer_projected_factor]: blueprint in:new-variables,
    eq:in:weightcomparison. *)
Theorem aer_projected_factor (T : G) :
  1-aer_radial_factor T (v x) <= aer_tilt Q T /\
  1-aer_radial_factor T (v x) <= 4*aer_radial_defect T (v x).
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (P x) surface sy.
have [A [L [toS fixed sym pair [_ small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
rewrite formula hom_compE (tang sy (pw ux)).
exact: (@aer_lifted_factor R n m A L small inv inv' Q toS fixed sym T _
  (tang sy (pw ux)) (unit sy (pw ux))).
Qed.

(** Source for [aer_projected_denominator]: blueprint in:frequency,
    following eq:in:heightidentity. *)
Theorem aer_projected_denominator :
  N (u (P x)) = 1 ->
  1 <= 4*(N (v x))^+2 /\
    `|((N (v x))^+2)^-1-1| <= 24*k*N (x-P x).
Proof.
move=> one.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (P x) surface sy.
have [A [L [toS fixed sym pair [curvature small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
rewrite formula hom_compE (tang sy (pw ux)).
have [low high] := @aer_inverse_radius_factor R n A L small inv' _ one.
have [/andP[_ ck] _] := aer_tube_form_norm tube ux form.
have bound := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck).
split=> //; apply: (le_trans high).
by rewrite -[leRHS]mulrA ler_wpM2l ?ler0n.
Qed.
End ProjectedRadius.
