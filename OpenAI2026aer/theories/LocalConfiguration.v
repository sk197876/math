(** OpenAI (2026), Lemma 2.7. Selection of one configuration
    for the majority, moment and support estimates.
    See blueprint lt:config. *)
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
  SelectionMeasure SelectionRoot SelectionRefined ConfigurationPowers
  SelectionInteger ConfigurationEstimates DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalConfiguration.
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
Variables (G0 : R) (qp : (0 < q)%N).
Local Notation B0' := (@metric_open_ball R Y).
Local Notation listQ := ('I_q -> R_n R j)%type.

(** Source for [aer_local_configuration_law]: blueprint lt:config,
    eq:lt:config-moment and eq:lt:config-sup. The enlargement
    is 32. The scalar estimate is used at radius 8r. *)
Definition aer_local_configuration_law (Cp Cb : R -> R) (delta0 C1 t0 : R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (W1 : set X) (Z0 : E -> Hom E (R_n R j))
    (DZ : E -> Hom E (Hom E (R_n R j)))
    (W : set X) (A : set Y) (phi : E -> T) (psi : Y -> X) (Q : set Y)
    (a : Y) (r d : R) (c : shape),
  let patch := (fun z => psi @` (B0' a z)) in
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  compact Q -> Q `<=` A -> B0' a (8*r) `<=` Q ->
  aer_chart_family A0 L0 h0 S V Z0 G0 psi a (2*r) ->
  aer_selection_frame S curved W1 Z0 DZ C0 (patch (8*r)) ->
  aer_selection_chart A0 L0 S (patch (8*r)) (patch (32*r)%R) (8*r) c ->
  aer_enlarged_integer k A0 q S V P psi a (2*r) c ->
  0 < r -> 0 <= d <= t0 ->
  let F := (fun z : bundle U => point S (pt (set_val z))) in
  let proj := (fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w))) in
  (proj (aer_tube_tilt tube) (patch (32*r)%R) +
    proj (@aer_tube_weight R n m S U Xi D curved) (patch (32*r)%R) <= (d*r^+m)%:E)%E ->
  exists u : listQ, [ /\
    aer_majority_configuration V (point S) P (aer_height_coordinates S Z0)
      Ha (patch r) u (C1*r*Num.sqrt d) delta0,
    aer_configuration_moments S V Z0 qp psi a d r u Cp &
    aer_configuration_sup S V Z0 qp psi a d r u Cb ].

Variables (B0 h delta K0 t delta1 K1 t1 delta0 : R).
Local Notation valid := (aer_selection_threshold n m k A0 L0 j q C0 h0 b B0 h delta K0 t).
Local Notation Cp := (aer_configuration_moment_constant m b t K0 (K0+G0*h0) (mass0 B0)).
Local Notation Cb := (aer_configuration_sup_constant m b t K0 (K0+G0*h0)).

(** Source for [aer_local_configuration_law_intro]: blueprint lt:config.
    The majority bound is refined before applying the two
    estimates to the initial list. *)
Lemma aer_local_configuration_law_intro :
  (0 < m <= n)%N -> 0 < A0 -> 0 < h0 -> 0 <= G0 -> 40 <= b ->
  valid -> 0 < delta0 -> 0 < delta1 <= 1/4 -> delta1*high0*M <= delta0*low ->
  majority B0 delta1 K1 t1 ->
  aer_local_configuration_law Cp Cb delta0 ((K0+2*K1)*2) (Num.min t t1).
Proof.
move=> /andP[mp md] ap hp gn large constants dp0 range1 enough refine
  S U tube Xi D curved V P W1 Z0 DZ W A phi psi Q a r d c patch
  geo chart cq qa oq charts frame top known rp /andP[dn dt] F proj defect.
rewrite le_min in dt; have /andP[dt0 dt1] := dt.
have e8 : 8*r = 4*(2*r) by ring.
have e32 : 32*r = 4*(4*(2*r)) by ring.
rewrite e8 in oq frame top; rewrite e32 in top defect.
have le : r <= 2*r by apply: (ler_peMl (ltW rp)); rewrite ler1n.
have sp := lt_le_trans rp le.
have more := ler_wpM2l dn (lerXn2r m (ltW rp) (ltW sp) le).
have higher : ((d*r^+m)%:E <= (d*(2*r)^+m)%:E)%E by rewrite lee_fin.
have [picked total] := aer_enlarged_selection geo ap constants large sp dn dt0
  top known (le_trans defect higher).
have le0 : 0 <= d <= t by rewrite dn dt0.
have raw := aer_refined_selection qp geo md ap hp gn constants large sp dn dt0
  total refine dt1 charts frame top le0 picked range1 dp0 enough.
destruct raw as [u [start many]].
have [moment upper] := aer_configuration_estimates geo md ap hp gn constants
  large sp dn dt0 total chart cq qa oq mp charts frame start.
have half : 2*r/2 = r by rewrite [2*r]mulrC mulfK.
rewrite half in moment upper many.
exists u; split=> //.
by rewrite -[(K0+2*K1)*2*r]mulrA.
Qed.
End LocalConfiguration.

Section ConfigurationLemma.
Variables (R : realType) (n m j q : nat) (k A0 L0 C0 h0 G0 : R).
Variable qp : (0 < q)%N.
Local Notation b := (64:R).
Local Notation K := ((2:R)^+m*(1+2^+m*k^+2)).
Local Notation high0 := (A0*euclidean_unit_ball_volume R m).
Local Notation err B0 := (K+A0*((8+4*q%:R)*B0)).
Local Notation mass0 B0 := (q%:R*high0+err B0).

(** Source for [aer_lemma_2_7]: OpenAI (2026), Lemma 2.7,
    blueprint lt:config. First choose the moment and support
    constants as functions of their respective exponents.
    The majority constant and the threshold may depend on the
    prescribed exceptional proportion. The overlap assertion
    is [aer_configuration_overlap]. *)
Theorem aer_lemma_2_7 :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 ->
  0 <= C0 -> 0 < h0 -> 0 <= G0 ->
  exists Cp Cb : R -> R, forall delta0 : R, 0 < delta0 ->
    exists C1 t0 : R, [ /\ 0 < C1, 0 < t0 &
      aer_local_configuration_law n m k A0 L0 j C0 h0 G0 qp Cp Cb delta0 C1 t0 ].
Proof.
move=> md kn ap lp cn hp gn.
have large : 40 <= b by rewrite ler_nat.
have bp := ler0n R 64.
have raw := aer_selection_threshold_exists j q md kn ap lp cn hp bp.
destruct raw as [B0 [h [delta [K0 [t constants]]]]].
have [bn kp tr _ _] := constants.
exists (aer_configuration_moment_constant m b t K0 (K0+G0*h0) (mass0 B0)),
  (aer_configuration_sup_constant m b t K0 (K0+G0*h0)).
move=> delta0 dp0.
have finer := aer_fine_selection_constants j q md kn ap lp cn bn bp dp0.
destruct finer as [delta1 [K1 [t1 [range1 enough kp1 tp1 refine]]]].
exists ((K0+2*K1)*2),(Num.min t t1); split.
- by rewrite mulr_gt0 // addr_gt0 // mulr_gt0.
- by rewrite lt_min (andP tr).1 tp1.
exact (aer_local_configuration_law_intro qp md ap hp gn large constants
  dp0 range1 enough refine).
Qed.
End ConfigurationLemma.
