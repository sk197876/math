(** OpenAI (2026), Lemma 2.1(3)–(4), blueprint lt:monotonicity.
    The trace inequality implies the weak inequality. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakSubharmonic.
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
Variable W : set X.
Local Notation cut := (@aer_bundle_cut R n m U W).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Hypotheses (var : allard_local_varifold V) (ow : open W) (wu : W `<=` U).

(** Source for [aer_weak_subharmonic]: blueprint lt:monotonicity,
    item:lt:mon:weak. Here g is the gradient of u, so the scalar
    differential on the projection of g gives the integrand. *)
Definition aer_weak_subharmonic (g : E -> E) :=
  forall (K : set X) (w : E -> R) (Dw : E -> H),
    compact K -> K `<=` W -> norm_class_all_orders GN GA W w ->
    is_norm_class_one_field N abs W w Dw ->
    (forall x, W x -> 0 <= w x) -> (forall x, W x -> ~ K x -> w x = 0) ->
    exists a : R, int (cut (fun z => Dw (pos z) (T z (g (pos z))))) a /\ a <= 0.

(** Source for [aer_trace_subharmonic]: blueprint lt:monotonicity,
    item:lt:mon:mean. Dg denotes the differential of the gradient. *)
Definition aer_trace_subharmonic (Dg : E -> Hom E E) :=
  measure_almost_everywhere_on V (pos @^-1` W)
    [set z | 0 <= IP (Dg (pos z)) (T z)].

Hypotheses (ou : open U) (stationary : var0).

(** Source for [aer_trace_implies_weak]: OpenAI (2026), Lemma 2.1,
    blueprint lt:monotonicity, proof of item:lt:mon:mean. *)
Theorem aer_trace_implies_weak (g : E -> E) (Dg : E -> Hom E E) :
  is_norm_class_one_field N N W g Dg ->
  aer_trace_subharmonic Dg -> aer_weak_subharmonic g.
Proof.
move=> field trace K w Dw ck kw smooth sw w0 off.
have [b ib] := @aer_weighted_divergence_summable R n m U V W var ow wu K w g Dg
  ck kw (norm_class_one_zero sw) off field.
have product x (wx : W x) (out : ~ K x) : w x *: g x = 0 by rewrite (off x wx out) scale0r.
have test := @aer_weighted_stationarity R n m U V W ou var stationary ow wu
  K w Dw g Dg ck kw sw field product.
have posb : 0 <= b.
  rewrite -lee_fin; apply: (summable_total_integral_le_almost var.1
    (real_total_zero_integral var.1) ib).
  have te := (measure_almost_everywhere_on_implication _ _ _).1 trace.
  apply: (measure_almost_everywhere_mono var.1 _ te)=> z tz.
  rewrite /= /aer_bundle_cut; case: asboolP=> // wz.
  exact: (mulr_ge0 (w0 _ wz) (tz wz)).
exists (0-b); split; last by rewrite subr_le0.
have diff := real_total_integral_subtract var.1 test ib.
move: diff; congr (is_measure_integral _ (real_total_integrand _) _); apply: funext=> z.
by rewrite /aer_bundle_cut; case: asboolP=> _; ring.
Qed.
End WeakSubharmonic.
