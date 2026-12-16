(** OpenAI (2026), Lemmas 2.5 and 2.7. Uniform choices
    before the centre, scale and varifold are given. *)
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
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionLaws.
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
Local Notation level S := (aer_selection_chart A0 L0 S).
Local Notation geom S Xi D curved V P := (aer_selection_tube k S Xi D curved V P).
Local Notation pick S V P := (aer_selected_patch k A0 S V P).

(** Source for [aer_patch_count_law]: blueprint lt:scalar.
    Use exceptional proportion one quarter for the scalar
    selection. Its linear error will identify the count on
    each smaller ball. *)
Definition aer_patch_count_law (B0 t : R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (I Z : set X) (s d : R) (c : shape),
  geom S Xi D curved V P -> level S I Z s c -> 0 <= d -> d <= t ->
  let F := (fun z : bundle U => point S (pt (set_val z))) in
  let proj := (fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w))) in
  ((R0 s)%:E * (proj (aer_tube_tilt tube) Z +
    proj (@aer_tube_weight R n m S U Xi D curved) Z) <= d%:E)%E ->
  exists q, pick S V P c s d B0 q.

(** Source for [aer_patch_count_constants]: blueprint lt:scalar
    and lt:config. Choose the coefficient before the error
    threshold for the descent. *)
Lemma aer_patch_count_constants :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 ->
  exists B0 t, [ /\ 0 <= B0, 0 < t & aer_patch_count_law B0 t ].
Proof.
move=> md kn ap lp.
have dp : 0 < (1/4:R) by rewrite divr_gt0.
have dh : (1/4:R) < 1/2 by lra.
have raw := aer_lemma_2_5 md kn ap lp dp dh.
destruct raw as [B0 [t [bn tp _ scalar]]].
exists B0,t; split=> //.
move=> S U tube Xi D curved V P I Z s d c hyp chart dn small F proj defect.
destruct c as [W A phi psi C M0 Q].
destruct hyp as [high [tensor [der [flat [curv [integral [stationary [proper smooth]]]]]]]].
destruct chart as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
have chosen := scalar S U tube Xi D curved V P W A phi psi C M0 Q s d
  high tensor der flat curv integral stationary proper smooth sys cm dc dm
  cq qa oq ow sp sl bounds density dn small defect.
destruct chosen as [mp [rp [mr [rr [w [q result]]]]]].
by exists q,mp,rp,mr,rr,w.
Qed.

Variables (j q : nat) (M1 C0 B0 delta : R).
Local Notation A1 := (R_n R j).
Local Notation listQ := ('I_q -> A1)%type.

(** Source for [aer_patch_majority_law]: blueprint lt:config,
    majority assertion. The bound M1 is for the outer patch. *)
Definition aer_patch_majority_law (K0 t : R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (I Z : set X) (s d : R) (c : shape),
  geom S Xi D curved V P -> level S I Z s c -> 0 <= d -> d <= t ->
  let F := (fun z : bundle U => point S (pt (set_val z))) in
  let proj := (fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w))) in
  ((R0 s)%:E * (proj (aer_tube_tilt tube) Z +
    proj (@aer_tube_weight R n m S U Xi D curved) Z) <= d%:E)%E ->
  ((R0 s)%:E * measure_pushforward (point S) (@local_varifold_weight R n m U V) Z
    <= M1%:E)%E ->
  forall (W1 : set X) (Z0 : E -> Hom E A1) (DZ : E -> Hom E (Hom E A1)),
  aer_selection_frame S curved W1 Z0 DZ C0 Z -> pick S V P c s d B0 q ->
  let g := aer_height_coordinates S Z0 in
  exists u : listQ, aer_majority_configuration V (point S) P g Ha I u
    (K0*s*Num.sqrt d) delta.

(** Source for [aer_patch_majority_constants]: blueprint lt:config,
    majority assertion. Use the same constants on subballs
    with the same bound on the normalised mass. *)
Lemma aer_patch_majority_constants :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 -> 0 <= M1 ->
  0 <= C0 -> 0 <= B0 -> 0 < delta ->
  exists K0 t, [ /\ 0 < K0, 0 < t & aer_patch_majority_law K0 t ].
Proof.
move=> md kn ap lp mn cn bn dp.
have raw := aer_lemma_2_7_majority j q md kn ap lp mn cn bn dp.
destruct raw as [K0 [t [kp tp majority]]].
exists K0,t; split=> //.
move=> S U tube Xi D curved V P I Z s d c hyp chart dn small F proj defect.
destruct c as [W A phi psi C M0 Q].
destruct hyp as [high [tensor [der [flat [curv [integral [stationary [proper smooth]]]]]]]].
destruct chart as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
move=> mass W1 Z0 DZ [sw [dz frame]] chosen.
destruct chosen as [mp [rp [mr [rr [w result]]]]].
have good := majority S U tube Xi D curved V P W A phi psi C M0 Q s d W1 Z0 DZ
  high tensor der flat curv integral stationary proper smooth sys cm dc dm
  cq qa oq ow sp sl bounds density dn small defect mass sw dz frame
  mp rp mr rr (1/4) w K result.
destruct good as [u [y [_ _ hu]]].
by exists u.
Qed.
End SelectionLaws.
