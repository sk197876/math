(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    Comparison with the mass of a smaller ball. *)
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
From OpenAI2026aer Require Import WeightedImage StationaryDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanLower.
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
Variables (alpha beta : R) (f df : R -> R).
Hypotheses (profile : aer_mean_cutoff (alpha^+2) (beta^+2) f df)
  (ah : 0 < alpha < 1).
Local Notation moment s := (cut (fun z => u (pos z)*f ((s^-1)^+2*t z))).

(** Source for [aer_mean_lower]: blueprint lt:monotonicity,
    eq:lt:mon:lower. Compare with a positive constant on an open ball. *)
Lemma aer_mean_lower (s a b : R) :
  0 < s <= r -> 0 < b -> (forall x, ball0 s x -> b <= u x) ->
  int (moment s) a -> b*(omega*(alpha*s)^+m) <= a.
Proof.
move=> /andP[s0 sr] b0 low hi.
have var := integral.1.
have /andP[a0 a1] := ah.
have rho0 := mulr_gt0 a0 s0.
have small : alpha*s < s by rewrite -{2}(mul1r s) ltr_pM2r.
have incl : closed0 (alpha*s) `<=` U.
  by move=> x hx; apply: inside; exact: (le_trans hx (le_trans (ltW small) sr)).
have mass := @aer_2_1_open_ball_mass R n m U V ou integral stationary p _
  support rho0 incl.
pose C := pos @^-1` ball0 (alpha*s).
have mc : measure_measurable V C.
  apply: (radon_open_measurable var.2).
  exact: ((continuousP pos).1 (@aer_position_continuous R n m U) _
    (metric_open_ball_open p (alpha*s))).
have law := @CharacteristicFunction.laws R L C.
have ib := @measure_positive_characteristic_integral R L V var.1 C _ b law mc b0.
rewrite -lee_fin EFinM.
apply: (le_trans (lee_wpmul2l (ltac:(by rewrite lee_fin ltW) : (0 <= b%:E)%E) mass)).
rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient /measure_pushforward /preimage.
change (is_true ((b%:E * V C <= a%:E)%E)).
apply: (@summable_total_integral_le_almost R L V var.1
  (fun z => b * @CharacteristicFunction.value R L C z) (moment s) _ _ ib hi).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
rewrite /= /aer_bundle_cut.
case: (pselect (C z))=> cz.
- have near : ball0 s (pos z) := lt_trans cz small.
  have wz : W (pos z) := lt_le_trans near sr.
  have len : N (j (pos z)) < alpha*s.
    change (ball0 (alpha*s) (pos z)) in cz.
    move: cz; rewrite /metric_open_ball /= (metric_sym p (pos z)); exact.
  have inner : (s^-1)^+2*t z <= alpha^+2.
    rewrite -exprMn; apply: lerXn2r=> //.
    + exact: (mulr_ge0 (ltac:(by rewrite invr_ge0 ltW) : 0 <= s^-1)
        (inner_norm_nonnegative hB _)).
    + exact: ltW a0.
    by rewrite mulrC ler_pdivrMr //; exact: ltW len.
  by rewrite (characteristic_on_set law cz) (asboolT wz) (aer_mean_inner profile inner)
    !mulr1; exact: low.
rewrite (characteristic_off_set law cz) mulr0; case: asboolP=> // wz.
exact: (mulr_ge0 (@u0 _ wz) (andP (aer_mean_range profile _)).1).
Qed.
(** Source for [aer_mean_centre]: blueprint lt:monotonicity,
    following eq:lt:mon:lower. For each b below the value at p
    choose a ball on which u is greater than b. *)
Theorem aer_mean_centre (F : R -> R) :
  (forall s : R, 0 < s <= r ->
    int (moment s) (F s) /\ F s*r^+m <= F r*s^+m) ->
  (omega*r^+m*alpha^+m)*u p <= F r.
Proof.
move=> cmp.
have wp : W p by rewrite /metric_open_ball /= mdistxx.
have f0 : 0 <= F r.
  have hi := (cmp r (andb_true_intro (conj r0 (lexx _)))).1.
  rewrite -lee_fin; apply: (summable_total_integral_le_almost integral.1.1
    (real_total_zero_integral integral.1.1) hi).
  apply: (measure_almost_everywhere_mono integral.1.1 _
    (measure_almost_everywhere_true integral.1.1))=> z _.
  rewrite /= /aer_bundle_cut; case: asboolP=> // wz.
  exact: (mulr_ge0 (@u0 _ wz) (andP (aer_mean_range profile _)).1).
case: (ltP 0 (u p))=> [p0|np].
  have coef0 : 0 <= omega*r^+m*alpha^+m.
    apply: mulr_ge0; last exact: (ltW (exprn_gt0 m (andP ah).1)).
    exact: (mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (ltW (exprn_gt0 m r0))).
  rewrite -[u p]expr1.
  apply: (@allard_power_left_limit R _ (F r) (u p/2) (u p) 1 coef0);
    [by lra | by lra | move=> b near bp].
  have b0 : 0 < b by lra.
  have cu := @aer_scalar_continuous_at R n W u p (norm_class_one_zero du) wp.
  have delta : 0 < u p-b by rewrite subr_gt0.
  have nb : nbhs (u p : line) (ball (u p : line) (u p-b)) by apply/nbhs_ballP; exists (u p-b).
  have /nbhs_ballP[d d0 sub] := cu _ nb.
  pose s := Num.min d r.
  have sr : 0 < s <= r by rewrite /s lt_min ge_min d0 r0 lexx orbT.
  have low x (hx : ball0 s x) : b <= u x.
    have close : mdist p x < d := lt_le_trans hx (ltac:(by rewrite /s ge_min lexx) : s <= d).
    have gap : `|u p-u x| < u p-b := sub x close.
    have := le_lt_trans (ler_norm _) gap; lra.
  have [hi bound] := cmp s sr.
  have main := le_trans (ler_wpM2r (ltW (exprn_gt0 m r0))
    (aer_mean_lower sr b0 low hi)) bound.
  rewrite expr1 -(ler_pM2r (exprn_gt0 m (andP sr).1)).
  apply: le_trans _ main; rewrite exprMn.
  have eqn : omega*r^+m*alpha^+m*b*s^+m =
      b*(omega*(alpha^+m*s^+m))*r^+m by ring.
  by rewrite eqn.
have zero : u p = 0 by apply/eqP; rewrite eq_le np (@u0 _ wp).
by rewrite zero mulr0.
Qed.
End MeanLower.
