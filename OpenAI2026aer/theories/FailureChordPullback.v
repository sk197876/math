(** OpenAI (2026), Lemma 7.2. Pullback of a continuous multiplier to the chart. *)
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
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals SignedChartAction VariationTest MassLinear.

From Federer Require Import CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardDual InwardChartMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordPullback.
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
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ka : K `<=` A).
Local Notation test := (@aer_inward_continuous R X S (fun _ => 0) 1).
Variable wide : set Y.
Local Notation I0 := (@metric_subset R Y wide).
Local Notation take := (set_val : I0 -> Y).
Local Notation line := (real_line_metric R).

(** Source for [aer_failure_chord_pullback]: blueprint ce:failed,
    eq:ce:limitidentities. The composition is continuous on
    any subset of the parameter patch. *)
Lemma aer_failure_chord_pullback (g : X -> R) :
    wide `<=` K -> test g ->
    continuous (fun i : I0 => (g (psi (take i)) : line)).
Proof.
move=> sub cg.
have ci := @metric_subset_inclusion_continuous R Y wide.
have index (i : I0) : wide (take i) := set_valP i.
have ax (i : I0) := @ka _ (@sub _ (index i)).
have into (i : I0) := (norm_coordinate_backward_membership chart (ax i)).1.
have cp : continuous (fun i : I0 => (psi (take i) : X)).
  move=> i B0 hx.
  have smooth := norm_class_continuous (norm_coordinate_class_backward chart).
  have loc := @aer_euclidean_class_continuous R m n A psi (take i) smooth (ax i).
  exact (ci i (psi @^-1` B0) (loc B0 hx)).
exact (@cg [the topologicalType of I0] _ cp into (fun _ => exprn_gt0 2 ltr01)).
Qed.
End FailureChordPullback.
