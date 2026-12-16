(** OpenAI (2026), Lemma 2.7. Choose the internal exceptional
    proportion and energy threshold independently of p and beta. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact MeasureIntegralUniqueness.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient BundleCut
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarMetric
  ScalarFactors WeightedDivision MultiplierBounds MultiplierLength MultiplierVariation
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum
  MultiplierScale MultiplierGradient MultiplierOscillation.
From Federer Require Import MeasureScaleIntegral.
From Allard Require Import AllardSliceProfile.
From OpenAI2026aer Require Import HeightFrame HeightComposition SmoothHalfline
  FibrePositions FibreOscillation TransitionWidth ScalarVolume RankConcentration FibreMatching FibreSelection ScalarOrder.

From Federer Require Import EuclideanBallVolume RegularMeasureUP MeasureFiniteUnionBound.
From OpenAI2026aer Require Import FibreTests MajoritySelection MajorityVolume
  ScalarSelection ListMatching ConfigurationConstants ConfigurationChart HeightCoordinates
  ScalarMass ConfigurationVolume ConfigurationFrame ConfigurationFibre.

From Federer Require Import MeasureSupport MeasureBinaryAddition CoveringFamilyUP.
From OpenAI2026aer Require Import ConfigurationMajority ConfigurationSupport PhysicalOrder
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart SelectionLaws SelectionBounds SelectionInterior CountThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionThreshold.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (k A0 L0 : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)*factor)).
Local Notation outer := [set x : Y | NT x < 4].
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation shape := (@aer_chart_maps R n m).
Variables (j q : nat) (C0 h0 b : R).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation low := (A0^-1*omega).
Local Notation high0 := (A0*omega).
Local Notation err B0 := (K+A0*((8+4*q%:R)*B0)).
Local Notation mass0 B0 := (q%:R*high0+err B0).
Local Notation M1 B0 := (mass0 B0 * b^+m).
Local Notation price := (omega*h0^+m).
Local Notation scalar B0 t := (aer_patch_count_law n m k A0 L0 B0 t).
Local Notation majority B0 delta K0 t :=
  (aer_patch_majority_law n m k A0 L0 j q (M1 B0) C0 B0 delta K0 t).

(** Source for [aer_selection_mass_nonnegative]: blueprint
    eq:lt:increment-two. The upper mass coefficient depends
    on the scalar selection but not on the majority bound. *)
Lemma aer_selection_mass_nonnegative B0 :
  0 < A0 -> 0 <= B0 -> 0 <= mass0 B0.
Proof.
move=> ap bn.
have mn := exprn_ge0 m (ler0n R 2).
have kn := mulr_ge0 mn (addr_ge0 ler01 (mulr_ge0 mn (sqr_ge0 k))).
have en : 0 <= err B0.
  apply: addr_ge0=> //; apply: mulr_ge0; first exact (ltW ap).
  exact (mulr_ge0 (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) (ler0n R q))) bn).
have wp := (euclidean_unit_ball_volumeE R m).2.
exact (addr_ge0 (mulr_ge0 (ler0n R q) (ltW (mulr_gt0 ap wp))) en).
Qed.

(** Source for [aer_selection_proportion]: blueprint lt:config,
    all support points. Allocate half the monotonicity bound
    to the exceptional fibres. *)
Lemma aer_selection_proportion :
  0 < A0 -> 0 < h0 ->
  exists h delta : R, [ /\ 0 < h, h*b^+m+h < low,
    0 < delta <= 1/4, delta*high0 <= h & q%:R*delta*high0 < price/2 ].
Proof.
move=> ap hp.
have wp := (euclidean_unit_ball_volumeE R m).2.
have vp := mulr_gt0 (ltac:(by rewrite invr_gt0) : 0 < A0^-1) wp.
have pp := mulr_gt0 wp (exprn_gt0 m hp).
have ph : 0 < price/2 by rewrite divr_gt0.
have [h [hn cut]] := aer_count_threshold (b^+m+1) vp.
have [d1 [dp1 hv]] := aer_count_threshold high0 hn.
have [d2 [dp2 low2]] := aer_count_threshold (q%:R*high0) ph.
pose delta := Num.min (1/4) (Num.min d1 d2).
have dn : 0 < delta by rewrite /delta !lt_min dp1 dp2 divr_gt0.
have /andP[dq /andP[le1 le2]] : (delta <= 1/4) && ((delta <= d1) && (delta <= d2)).
  by rewrite -!le_min.
exists h,delta; split=> //.
- by have := cut h (ltW hn) (lexx _); rewrite mulrDl mul1r [b^+m*h]mulrC.
- by rewrite dn dq.
- by rewrite mulrC; exact (ltW (hv _ (ltW dn) le1)).
by rewrite mulrAC; exact (low2 _ (ltW dn) le2).
Qed.

(** Source for [aer_selection_threshold]: blueprint lt:config,
    before eq:lt:increment-two. The same choice controls the
    count, the mass and the first distance estimate. *)
Definition aer_selection_threshold (B0 h delta K0 t : R) :=
  [ /\ 0 <= B0, 0 < K0, 0 < t <= 1, h*b^+m+h < low &
    [ /\ 0 < delta <= 1/4, delta*high0 <= h,
      (exists T0, t <= T0 /\ scalar B0 T0),
      (exists T0, t <= T0 /\ majority B0 delta K0 T0) &
      forall d, 0 <= d -> d <= t ->
        A0*(2*(B0*d)) <= h /\ q%:R*delta*high0+(err B0+K)*d < price ] ].

(** Source for [aer_selection_threshold_exists]: blueprint
    lt:config. First choose the linear coefficient for the
    scalar count. This fixes the mass bound for the majority
    theorem on every smaller ball. *)
Theorem aer_selection_threshold_exists :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 -> 0 <= C0 ->
  0 < h0 -> 0 <= b ->
  exists B0 h delta K0 t, aer_selection_threshold B0 h delta K0 t.
Proof.
move=> md kn ap lp cn hp bn.
have [B0 [t0 [bn0 tp0 count]]] := aer_patch_count_constants md kn ap lp.
have [h [delta [hn small dr short pay]]] := aer_selection_proportion ap hp.
have mn := mulr_ge0 (aer_selection_mass_nonnegative ap bn0) (exprn_ge0 m bn).
have raw := aer_patch_majority_constants j q md kn ap lp mn cn bn0 (andP dr).1.
destruct raw as [K0 [t1 [kp tp1 pick]]].
have wp := (euclidean_unit_ball_volumeE R m).2.
have pp := mulr_gt0 wp (exprn_gt0 m hp).
have ph : 0 < price/2 by rewrite divr_gt0.
have [t2 [tp2 ct]] := aer_count_threshold (A0*2*B0) hn.
have [t3 [tp3 eta]] := aer_count_threshold (err B0+K) ph.
pose t := Num.min 1 (Num.min t0 (Num.min t1 (Num.min t2 t3))).
have tn : 0 < t by rewrite /t !lt_min tp0 tp1 tp2 tp3 ltr01.
have /andP[t4 /andP[le0 /andP[le1 /andP[le2 le3]]]] :
    (t <= 1) && ((t <= t0) && ((t <= t1) && ((t <= t2) && (t <= t3)))).
  by rewrite -!le_min.
exists B0,h,delta,K0,t; split=> //; first by rewrite tn t4.
split=> //; [by exists t0|by exists t1|].
move=> d dn dt; split.
- by rewrite !mulrA; exact (ltW (ct _ dn (le_trans dt le2))).
by have := ltrD pay (eta _ dn (le_trans dt le3)); rewrite -splitr.
Qed.
End SelectionThreshold.
