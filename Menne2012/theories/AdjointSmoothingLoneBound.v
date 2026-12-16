(** Menne (2012), Lemma 7.8, p. 42.
    The positive unit convolution has norm at most one on L1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity
  NormRegularity NormClassZeroTotalMeasurable RealMetricBackground
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  ScalarNormMetricCompleteness LocalUniquenessExample
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealNormed MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableTotalBasic MeasurableRealEmbedding BorelFunctionBasic TopologicalBorel
  CompleteMetricUP VectorDaniellHypotheses VectorDaniellPairingMeasurability LocallyIntegrableVectorFieldUP
  SmoothingConvolutionUP CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  SmoothingNormMajorant.
From Menne2012 Require Import AdjointContraction AdjointContractionSmoothing.
From Menne2012 Require Import AdjointSmoothingMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothingLoneBound.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation T := (real_norm_metric_space GX).
Local Notation S := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).

Theorem menne_adjoint_smoothing_lone_bound
    (w : X -> R^o) (f g : X -> V) (eps b : R) :
  is_complete_metric_space TV -> is_separable_normed_space GV ->
  is_locally_integrable_vector_field GX GV Leb f ->
  norm_class_all_orders GX GS setT w ->
  (forall z, eps < NX z -> w z = 0) ->
  (forall z, 0 <= w z) -> Int w 1 ->
  Int (fun z => NV (f z)) b ->
  is_smoothing_convolution GV w f g ->
  exists d : R, Int (fun z => NV (g z)) d /\ d <= b.
Proof.
move=> hComplete hSep hField hw hOff hWnn hMass hb hConv.
pose F z := NV (f z).
have hF := @real_integrand_measurable_scalar_norm R X Leb hLeb F hb.1.
have hFabs : Int (fun x => NR (F x)) b.
  apply: (measure_integral_graph_equivalent _ hb)=> x z.
  by rewrite !real_total_integrand_graph (ger0_norm (real_seminorm_nonnegative GV.1 _)).
have hLocal := @menne_adjoint_lone_locally_integrable R m R^o NR GS F b hF hFabs.
have [G hG] := @compact_smooth_convolution_exists R m R^o NR GS
  (@scalar_norm_metric_complete R) (@scalar_norm_separable R) F hLocal w hw eps hOff.
have hB := @menne_adjoint_scalar_smoothing_mass R m w F G b
  (norm_class_continuous (hw 0%N)) hWnn hMass (fun z => real_seminorm_nonnegative GV.1 (f z)) hb hG.
have hNormBound := @smoothing_convolution_norm_majorant R m V NV GV
  w f g F G hWnn hConv hG (fun _ => lexx _).
have hGClass := @compact_smooth_convolution_smooth R m V NV GV
  hComplete hSep f hField w eps g hw hOff hConv.
have hopen U : @open T U -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hGmeas := @norm_class_zero_total_measurable R X V NX NV GX GV Leb hLeb hopen g
  (norm_class_continuous (hGClass 0%N)).
have hNorm := @measurable_total_borel_postcomposition R X TV (real_line_metric R)
  Leb hLeb g _ hGmeas (continuous_borel_function (@real_norm_metric_norm_continuous R V NV GV)).
have hEmbed := measurable_total_real_embedding hLeb hNorm.
have hGN : is_measure_measurable_function Leb (real_total_integrand (fun z => NV (g z))).
  apply: (measurable_function_graph_equivalent _ hEmbed)=> x z.
  by rewrite real_total_integrand_graph.
have hDom z : `|NV (g z)| <= G z.
  by rewrite (ger0_norm (real_seminorm_nonnegative GV.1 _)); exact: hNormBound z.
have [d [hd hDB]] := @real_total_dominated_integral R X Leb hLeb
  (fun z => NV (g z)) G b hGN hB hDom.
exists d; split=> //.
exact: le_trans (ler_norm _) hDB.
Qed.
End SmoothingLoneBound.
