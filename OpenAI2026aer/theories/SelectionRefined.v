(** OpenAI (2026), Lemma 2.7. The exceptional set on the
    concentric ball of half the radius. See blueprint lt:config. *)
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
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart SelectionLaws SelectionBounds SelectionInterior CountThreshold SelectionThreshold.

From Federer Require Import FiniteNormEquivalence NormClassZeroTopology BorelContinuousRegion.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import SelectionStep BorelJacobian
  SelectionMeasure SelectionRoot DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionRefined.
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
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).
Variables (G0 B0 h delta K0 t : R) (qp : (0 < q)%N).
Local Notation valid := (aer_selection_threshold n m k A0 L0 j q C0 h0 b B0 h delta K0 t).
Local Notation room I s := (aer_selection_room S V I s Z0 h0 G0).
Local Notation wrong := [set x | count x <> (q%:R)%:E].
Local Notation cfg psi :=
  (aer_patch_configuration V p P g qp psi low h (mass0 B0) K0 (K0+G0*h0)).
Local Notation sel psi :=
  (aer_patch_selection V p P g qp psi low h (mass0 B0) K0 (K0+G0*h0) tau).
Local Notation B0' := (@metric_open_ball R Y).
Variable psi : Y -> X.
Local Notation patch y r := (psi @` (B0' y r)).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (md : (m <= n)%N) (ap : 0 < A0) (hp : 0 < h0) (gn : 0 <= G0)
  (constants : valid).
Variables (a : Y) (s d : R).
Local Notation root := (patch a s).
Local Notation inner := (patch a (s/2)).
Local Notation wide := (patch a (4*s)).
Local Notation family := (aer_chart_family A0 L0 h0 S V Z0 G0 psi a s).
Local Notation axes := (aer_selection_frame S curved W1 Z0 DZ C0 wide).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d) (dt : d <= t)
  (total : (tau wide <= (d*s^+m)%:E)%E).
Variables (delta1 K1 t1 : R).
Local Notation law1 := (majority B0 delta1 K1 t1).
Hypotheses (refine : law1) (dt1 : d <= t1).
Local Notation width := ((K0+2*K1)*s*Num.sqrt d).
Variable delta0 : R.

(** Source for [aer_fine_selection_constants]: blueprint lt:config,
    selection at the root. Allow for the ratio of the reference
    volumes of the two concentric balls. *)
Theorem aer_fine_selection_constants :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 -> 0 <= C0 ->
  0 <= B0 -> 0 <= b -> 0 < delta0 ->
  exists delta2 K2 t2,
    [ /\ 0 < delta2 <= 1/4, delta2*high0*M <= delta0*low,
      0 < K2, 0 < t2 & majority B0 delta2 K2 t2 ].
Proof.
move=> dim kn an lp cn bn bp dp.
have vp := mulr_gt0 (ltac:(by rewrite invr_gt0) : 0 < A0^-1)
  (euclidean_unit_ball_volumeE R m).2.
have [r [rp small]] := aer_count_threshold (high0*M) (mulr_gt0 dp vp).
pose delta2 := Num.min r (1/4).
have pa : 0 < delta2 by rewrite /delta2 lt_min rp divr_gt0.
have /andP[le1 le2] : (delta2 <= r) && (delta2 <= 1/4) by rewrite -le_min.
have mn := mulr_ge0 (aer_selection_mass_nonnegative m k q an bn) (exprn_ge0 m bp).
have raw := aer_patch_majority_constants j q dim kn an lp mn cn bn pa.
destruct raw as [K2 [t2 [kp tp choose]]].
exists delta2,K2,t2; split=> //; first by rewrite pa le2.
by rewrite -mulrA mulrC; exact (ltW (small _ (ltW pa) le1)).
Qed.

(** Source for [aer_selection_half]: blueprint lt:config,
    selection at the root. Keep the list and restrict its
    matching estimate to the smaller ball. *)
Lemma aer_selection_half (c : shape) (u : listQ) :
  family -> aer_selection_chart A0 L0 S root wide s c ->
  0 <= delta1 -> 0 <= delta0 -> delta1*high0*M <= delta0*low ->
  maj root u width delta1 -> maj inner u width delta0.
Proof.
move=> charts chart dp1 dp0 enough many.
have half : 0 < s/2 <= s.
  apply/andP; split; first by rewrite divr_gt0.
  rewrite ler_pdivrMr //; apply: ler_peMr; first exact (ltW sp).
  by rewrite ler1n.
have sub : inner `<=` root.
  move=> y [x ix <-]; exists x=> //; exact (lt_le_trans ix (andP half).2).
have ba : B0' a (4*(s/2)) `<=` B0' a (4*s).
  move=> x ix; exact (lt_le_trans ix (ler_wpM2l (ler0n R 4) (andP half).2)).
have [c' [chart' room0]] := charts _ _ half ba.
have hi := (andP (aer_patch_volume_bounds chart ap)).2.
have lo := (andP (aer_patch_volume_bounds chart' ap)).1.
apply: (aer_majority_transport (@hausdorff_measure_is_measure R X m)
  sub many (aer_matches_refl u)); first by rewrite addr0.
have n1 : (0 <= delta1%:E)%E by rewrite lee_fin.
have n0 : (0 <= delta0%:E)%E by rewrite lee_fin.
apply: (le_trans (lee_wpmul2l n1 hi)).
apply: (le_trans _ (lee_wpmul2l n0 lo)).
rewrite -!EFinM lee_fin !mulrA.
have eq : s^+m = M*(s/2)^+m by rewrite -exprMn mulrC divfK.
rewrite [s^+m]eq mulrA.
rewrite !mulrA in enough.
exact (ler_wpM2r (exprn_ge0 m (ltW (andP half).1)) enough).
Qed.
(** Source for [aer_refined_selection]: blueprint lt:config,
    majority assertion. The integer on the enlarged ball
    determines the integer on the first ball of the descent. *)
Theorem aer_refined_selection (c : shape) (e : R) :
  family -> axes ->
  aer_selection_chart A0 L0 S wide (patch a (4*(4*s))) (4*s) c ->
  0 <= e <= t -> aer_selected_patch k A0 S V P c (4*s) e B0 q ->
  0 < delta1 <= 1/4 -> 0 < delta0 -> delta1*high0*M <= delta0*low ->
  exists u : listQ, cfg psi a s d u /\ maj inner u width delta0.
Proof.
move=> charts frame top le picked range1 dp0 enough.
have [mass few] := aer_initial_selection_bounds qp ap constants large sp top le picked.
have rs : 0 < s <= s by rewrite sp lexx.
have [c0 [chart inside]] := charts a s rs (@subset_refl Y _).
have raw := aer_initial_selection qp geo md ap hp gn constants sp dn dt total
  refine dt1 chart frame inside mass few range1.
destruct raw as [u [start many]].
exists u; split=> //.
exact (aer_selection_half charts chart (ltW (andP range1).1) (ltW dp0) enough many).
Qed.
End SelectionRefined.
