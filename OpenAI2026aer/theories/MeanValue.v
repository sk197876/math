(** OpenAI (2026), Lemma 2.1(3)–(4), blueprint lt:monotonicity.
    Mean-value inequalities for a stationary integral varifold. *)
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
From OpenAI2026aer Require Import WeightedImage StationaryDensity MeanLower MeanUpper.
From Federer Require Import MeasureIntegralGraphEquivalence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanValue.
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
Variables (u : E -> R) (Du : E -> H) (g : E -> E).
Local Notation t := (fun z : L => sq (pos z)).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation ball0 := (@metric_open_ball R X p).
Local Notation closed0 := (@metric_closed_ball R X p).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : var0) (support : measure_support weight p) (r0 : 0 < r)
  (inside : closed0 r `<=` U)
  (du : is_norm_class_one_field N abs W u Du) (u0 : forall x, W x -> 0 <= u x).
Hypotheses (m0 : (0 < m)%N)
  (grad : forall x, W x -> is_differential_gradient B (Du x) (g x)).
Local Notation conclusion := (exists b : \bar R,
  is_measure_subset_integral weight W (real_total_integrand u) b /\
  ((omega*r^+m*u p)%:E <= b)%E).

(** Source for [aer_2_1_weak_mean]: OpenAI (2026), Lemma 2.1(3),
    blueprint lt:monotonicity, item:lt:mon:weak. *)
Theorem aer_2_1_weak_mean :
  @aer_weak_subharmonic R n m U V W g -> conclusion.
Proof.
move=> weak.
have wu : W `<=` U by move=> x hx; apply: inside; exact: ltW hx.
have wp : W p by rewrite /metric_open_ball /= mdistxx.
have [b [full value]] := aer_bundle_ball_integral integral du u0.
exists b; split=> //.
have nonneg : 0 <= omega*r^+m*u p.
  exact: (mulr_ge0 (mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2)
    (ltW (exprn_gt0 m r0))) (@u0 _ wp)).
apply: (@aer_mean_plateau_limit R m _ b nonneg)=> alpha ah.
have /andP[a0 a1] := ah.
pose beta := (alpha+1)/2.
have [ab b1] := midf_lt a1.
have bh : 0 < beta < 1 by rewrite (lt_trans a0 ab) b1.
have gap : alpha^+2 < beta^+2.
  rewrite !expr2; apply: (@lt_trans _ _ (beta*alpha)).
  - by rewrite ltr_pM2r //.
  by rewrite ltr_pM2l //; exact: (andP bh).1.
have [f [df profile]] := aer_mean_cutoff_exists gap.
have [F cmp] := aer_mean_monotonicity du u0 integral.1 wu r0 grad
  ou stationary weak profile bh m0.
have low := aer_mean_centre ou integral stationary support r0 inside du u0 profile ah cmp.
have hi := (cmp r (andb_true_intro (conj r0 (lexx _)))).1.
have upper := aer_mean_upper integral u0 (aer_mean_range profile) hi full.
by apply: (le_trans _ upper); rewrite lee_fin (mulrAC _ (u p)); exact: low.
Qed.

(** Source for [aer_2_1_trace_mean]: OpenAI (2026), Lemma 2.1(4),
    blueprint lt:monotonicity, item:lt:mon:mean. The fields Du and Dg
    are the actual differentials of u and its gradient on the ball. *)
Theorem aer_2_1_trace_mean (Dg : E -> Hom E E) :
  is_norm_class_one_field N N W g Dg ->
  @aer_trace_subharmonic R n m U V W Dg -> conclusion.
Proof.
move=> field trace.
have wu : W `<=` U by move=> x hx; apply: inside; exact: ltW hx.
apply: aer_2_1_weak_mean.
exact: (aer_trace_implies_weak integral.1 (metric_open_ball_open p r)
  wu ou stationary field trace).
Qed.
End MeanValue.
