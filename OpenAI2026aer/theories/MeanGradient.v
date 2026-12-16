(** OpenAI (2026), Lemma 2.1(3)–(4), blueprint lt:monotonicity.
    Differentiability of the gradient in Euclidean coordinates. *)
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

From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity BundleCut.
From Federer Require Import DifferentialGradientUP.

From Federer Require Import NormClassOneActualField NormClassOneRestriction.
From OpenAI2026aer Require Import RadialProjection WeakSubharmonic RadialMeanTest RadialMeanIdentity.
From Allard Require Import AllardRadialSmoothLocalisation.
From OpenAI2026aer Require Import CutoffRemainder ScaledMean MeanMonotonicity.
From Federer Require Import EuclideanBallVolume EuclideanLebesgueDimensions MeasureSupportUP
  MeasureSubsetIntegral RealSubsetIntegralGraph MeasureIntegralComparison MeasureNonnegativeIntegral
  PartialExtendedOrderLoci PartialFunctionUP MeasureFiniteCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed BorelContinuousRegion TopologicalBorel
  BorelFunctionBasic RealTotalCharacteristicBounds PushforwardIntegral
  MeasurePushforward PartialFunctionPrecomposition RadonMeasureUP.
From Allard Require Import AllardMonotonicityLemma.
From OpenAI2026aer Require Import WeightedImage StationaryDensity MeanLower MeanUpper MeanValue.
From Federer Require Import NormRegularityFiniteSum EssentialKernelDirectionalDerivative.
From Allard Require Import AllardZeroSetTangency.
From Federer Require Import MeasureIntegralGraphEquivalence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanGradient.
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
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).

Variables (p : X) (r : R).
Local Notation W := (metric_open_ball p r).
Local Notation cut := (@aer_bundle_cut R n m U W).
Local Notation j := (fun x : X => x-p).
Local Notation sq := (fun x : X => N (j x)^+2).
Local Notation P := (fun z : L => (inc z).2).
Variable u : E -> R.
Local Notation t := (fun z : L => sq (pos z)).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation ball0 := (@metric_open_ball R X p).
Local Notation closed0 := (@metric_closed_ball R X p).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : var0) (support : measure_support weight p) (r0 : 0 < r)
  (inside : closed0 r `<=` U)
  (u0 : forall x, W x -> 0 <= u x).
Hypothesis m0 : (0 < m)%N.
Local Notation conclusion := (exists b : \bar R,
  is_measure_subset_integral weight W (real_total_integrand u) b /\
  ((omega*r^+m*u p)%:E <= b)%E).
Local Notation grad := (@coordinate_gradient R n).
Local Notation e := (@coordinate_basis R n).

(** Source for [aer_mean_gradient_class]: blueprint lt:monotonicity,
    item:lt:mon:mean. Each component of the gradient is a directional
    derivative, as in Federer (1969), 3.1.11, p. 221. *)
Lemma aer_mean_gradient_class (Du : E -> H) j :
  norm_class GN GA W u j.+1 ->
  (forall x, W x -> has_norm_differential N abs W u x (Du x)) ->
  norm_class GN GN W (grad Du) j.
Proof.
move=> smooth diff.
have op := @aer_ball_interior R n p r.
apply: (@norm_class_finite_sum R E E N N GN GN W [the finType of 'I_n]
  (fun i x => Du x (e i) *: e i) j op)=> i.
apply: norm_class_scalar_product.
- exact: (actual_directional_derivative_class (e i) smooth diff).
exact: (@norm_class_constant R E E N N GN GN W (e i) j op).
Qed.

(** Source for [aer_2_1_weak]: OpenAI (2026), Lemma 2.1(3),
    blueprint lt:monotonicity, item:lt:mon:weak. *)
Theorem aer_2_1_weak :
  norm_class GN GA W u 1 ->
  (forall Du, is_norm_class_one_field N abs W u Du ->
    @aer_weak_subharmonic R n m U V W (grad Du)) -> conclusion.
Proof.
move=> smooth weak.
have [Du du] := (@norm_class_firstP R E R^o N abs GN GA W u).1 smooth.
have rule x (_ : W x) : is_differential_gradient B (Du x) (grad Du x).
  by move=> v; rewrite coordinate_gradientE (inner_symmetric hB).
exact: (aer_2_1_weak_mean ou integral stationary support r0 inside du u0 m0
  rule (weak _ du)).
Qed.

(** Source for [aer_2_1_mean]: OpenAI (2026), Lemma 2.1(4),
    blueprint lt:monotonicity, item:lt:mon:mean. *)
Theorem aer_2_1_mean :
  norm_class GN GA W u 2 ->
  (forall Du Dg, is_norm_class_one_field N abs W u Du ->
    is_norm_class_one_field N N W (grad Du) Dg ->
    @aer_trace_subharmonic R n m U V W Dg) -> conclusion.
Proof.
move=> smooth trace.
apply: (aer_2_1_weak (norm_class_lower (leqnSn 1) smooth))=> Du du.
have cg := @aer_mean_gradient_class Du 1 smooth
  (fun x wx => norm_class_one_differential du wx).
have [Dg dg] := (@norm_class_firstP R E E N N GN GN W (grad Du)).1 cg.
have wu : W `<=` U by move=> x hx; apply: inside; exact: ltW hx.
exact: (aer_trace_implies_weak integral.1 (metric_open_ball_open p r)
  wu ou stationary dg (trace _ _ du dg)).
Qed.
End MeanGradient.
