(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    The integral over the full ball may be infinite. *)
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
From OpenAI2026aer Require Import WeightedImage StationaryDensity MeanLower.
From Federer Require Import MeasureIntegralGraphEquivalence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanUpper.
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


(** Source for [aer_bundle_ball_integral]: blueprint lt:monotonicity,
    eq:lt:mon:upper. Integrate first on the local Grassmann bundle,
    then pass to the weight. *)
Lemma aer_bundle_ball_integral :
  exists b : \bar R,
    is_measure_integral V (real_total_integrand (cut (fun z => u (pos z)))) b /\
    is_measure_subset_integral weight W (real_total_integrand u) b.
Proof.
have var := integral.1.
pose h (x : X) := if pselect (W x) then u x else 0.
have on x (wx : W x) : h x = u x by rewrite /h; case: pselect.
have off x (wx : ~ W x) : h x = 0 by rewrite /h; case: pselect.
have bh := @borel_continuous_region_extension X line W u 0
  (open_borel_set (metric_open_ball_open p r))
  (fun x wx => @aer_scalar_continuous_at R n W u x (norm_class_one_zero du) wx).
have cp := @aer_position_continuous R n m U.
have meas := @aer_borel_real_integrand R [the topologicalType of L] V var.1 var.2
  (fun z => h (pos z)) (borel_function_composition (continuous_borel_function cp) bh).
have nonneg z : 0 <= h (pos z).
  rewrite /h; case: pselect=> // wz; exact: (@u0 _ wz).
have [b hi] : exists b, is_measure_integral V
    (real_total_integrand (fun z => h (pos z))) b.
  esplit; exact: (nonnegative_measurable_function_integral var.1 meas
    (real_total_nonnegative_almost var.1 nonneg)).1.
esplit; split.
- have same : cut (fun z => u (pos z)) = (fun z => h (pos z)).
    apply: funext=> z; rewrite /aer_bundle_cut; case: asboolP=> wz.
    - exact: esym (on _ wz).
    exact: esym (off _ wz).
  by rewrite same; exact hi.
apply: ((@real_subset_integral_total R X weight W u h _ on off).2).
have pre : is_measure_integral V
    (partial_function_precompose pos (real_total_integrand h)) b.
  apply: (@measure_integral_graph_equivalent R L V _ _ _ _ hi)=> z y.
  change (partial_function_graph (real_total_integrand (fun z => h (pos z))) z y <->
    partial_function_graph (real_total_integrand h) (pos z) y).
  by rewrite !real_total_integrand_graph.
have same : weight = measure_pushforward pos V.
  by rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient
    /measure_pushforward /preimage.
rewrite same; exact: ((@measure_pushforward_integral_iff R L X V var.1 pos _ pre.1 _).1 pre).
Qed.
(** Source for [aer_mean_upper]: blueprint lt:monotonicity,
    eq:lt:mon:upper. A cutoff between zero and one can only
    decrease the integral. *)
Lemma aer_mean_upper (f : R -> R) (a : R) (b : \bar R) :
  (forall z, 0 <= f z <= 1) ->
  int (cut (fun z => u (pos z)*f ((r^-1)^+2*t z))) a ->
  is_measure_integral V (real_total_integrand (cut (fun z => u (pos z)))) b ->
  (a%:E <= b)%E.
Proof.
move=> range_f hi full.
apply: (summable_total_integral_le_almost integral.1.1 hi full).
apply: (measure_almost_everywhere_mono integral.1.1 _
  (measure_almost_everywhere_true integral.1.1))=> z _.
rewrite /= /aer_bundle_cut; case: asboolP=> // wz.
by rewrite ler_piMr ?(@u0 _ wz) //; exact: (andP (range_f _)).2.
Qed.

(** Source for [aer_mean_plateau_limit]: blueprint lt:monotonicity,
    the last limit in the proof of item:lt:mon:weak. *)
Lemma aer_mean_plateau_limit (A : R) (b : \bar R) :
  0 <= A -> (forall alpha : R, 0 < alpha < 1 ->
    ((A*alpha^+m)%:E <= b)%E) -> (A%:E <= b)%E.
Proof.
move=> A0; case: b=> [b| |] bound; [ |by rewrite leey | ].
- have small : 0 < (1:R)/2 by lra.
  have half : (1:R)/2 < 1 by lra.
  rewrite lee_fin -[A](mulr1 A) -[1 in leLHS](expr1n R m).
  apply: (@allard_power_left_limit R A b _ _ m A0 small half)=> s hs s1.
  by rewrite -lee_fin; apply: bound; rewrite (lt_le_trans small hs) s1.
by have := bound (1/2) (ltac:(by apply/andP; split; lra)); rewrite leeNy_eq.
Qed.
End MeanUpper.
