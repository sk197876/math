(** OpenAI (2026), Proposition 4.3. Coordinate measures of
    the tilt and curvature terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionPreimages PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals SignedChartAction VariationTest MassLinear.

From Federer Require Import MeasureDensity MeasureIntegralUniqueness RadonBorelRegularity.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import WeightedImage InwardChartMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationProjected.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi K).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).


Variable Z : topologicalType.
Variable mu : set Z -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu).
Variable p : Z -> X.
Hypothesis cp : continuous p.
Variable w : Z -> line.
Hypotheses (wn : forall z, 0 <= w z) (cw : continuous w).
Local Notation proj := (measure_pushforward p (measure_with_density mu (real_total_integrand w))).

(** Source for [aer_separation_projected]: blueprint
    eq:st:measures and eq:ct:nearhit-scalar. The test on
    the base is extended by zero outside the compact patch. *)
Lemma aer_separation_projected (f : Y -> line) (a : R) :
  continuous f -> int mu (fun z => back f (p z) * w z) a ->
  radon_value (coord proj) f = a.
Proof.
move=> cf iu.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X)
  (aer_chart_compact_image chart ck ka)).
have bf := aer_chart_lift_borel chart ck ka (continuous_borel_function cf).
have image := @aer_weighted_image_integral R Z X mu mm rm p cp w wn cw _ a bf iu.
have mp := @aer_weighted_image_measure R Z X mu mm p w wn.
have bd := @aer_weighted_image_borel R Z X mu mm rm p cp w wn _ bp.
exact (radon_valueP (aer_chart_lift_integral mp bd image)).
Qed.
End SeparationProjected.
