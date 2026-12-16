(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    We localise the weight once for all smaller radii. *)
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
From OpenAI2026aer Require Import CutoffRemainder ScaledMean.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanLocalisation.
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
Hypotheses (du : is_norm_class_one_field N abs W u Du)
  (u0 : forall x, W x -> 0 <= u x)
  (var : allard_local_varifold V) (wu : W `<=` U) (r0 : 0 < r).
Local Notation t := (fun z : L => sq (pos z)).


(** Source for [aer_mean_localisation]: blueprint lt:monotonicity,
    following eq:lt:mon:cutoff. The integral with the localised
    weight exists for every continuous profile. *)
Theorem aer_mean_localisation (C : set X) :
  compact C -> C `<=` W -> exists w : L -> R,
  [/\ (forall z, 0 <= w z),
      (forall z, w z != 0 -> 0 <= t z <= r^+2),
      (forall k : line -> line, continuous k ->
        summable_real_functions V (fun z => w z*k (t z))) &
      forall k : R -> R, (forall x, ~ C x -> k (sq x) = 0) ->
        (fun z => w z*k (t z)) = cut (fun z => u (pos z)*k (t z)) ].
Proof.
move=> cc cw.
have ow := metric_open_ball_open p r.
have [chi [Dchi [H0 [K [_ [[_ [ch plateau]] [ck [kw off]] [reg loc] _ _]]]]]] :=
  @allard_radial_smooth_localisation R n W C ow cc cw.
pose w := cut (fun z => u (pos z)*chi (pos z)).
exists w; split.
- move=> z; rewrite /w /aer_bundle_cut; case: asboolP=> // wz.
  exact: (mulr_ge0 (@u0 _ wz) (andP (loc (pos z))).1).
- move=> z; rewrite /w /aer_bundle_cut; case: asboolP=> [wz _|_]; last by rewrite eqxx.
  have nx : N (j (pos z)) < r.
    move: wz; rewrite /metric_open_ball /= (metric_sym p (pos z)); exact.
  by rewrite sqr_ge0 (lerXn2r 2 (inner_norm_nonnegative hB _) (ltW r0) (ltW nx)).
- move=> k hk.
  have eqn : (fun z => w z*k (t z)) =
      cut (fun z => u (pos z)*chi (pos z)*k (t z)).
    by apply: funext=> z; rewrite /w /aer_bundle_cut; case: asboolP=> // _; rewrite mul0r.
  rewrite eqn; apply: (@aer_cut_summable R n m U V W var ow wu K _ ck kw).
  + move=> z wz; have cp := @aer_position_continuous R n m U z.
    have cu := @aer_scalar_continuous_at R n W u (pos z) (norm_class_one_zero du) wz.
    have cs := (@norm_class_zeroP R E R^o N abs GN GA setT sq).1
      ((@aer_radius_square_smooth R n p).1 0%N).
    have ct := @aer_scalar_continuous_at R n setT sq (pos z) cs I.
    exact: (cvgM (cvgM (continuous_comp cp cu) (continuous_comp cp (reg _)))
      (continuous_comp (continuous_comp cp ct) (hk _))).
  by move=> z _ out; rewrite (off _ out).1 mulr0 mul0r.
move=> k zero; apply: funext=> z.
rewrite /w /aer_bundle_cut; case: asboolP=> wz; last by rewrite mul0r.
case: (pselect (C (pos z)))=> cz.
- by rewrite (plateau _ (ch _ cz)) mulr1.
by rewrite (zero _ cz) !mulr0.
Qed.
End MeanLocalisation.
