(** OpenAI (2026), Lemma 2.7 in one coordinate system.
    See blueprint lt:config, eq:lt:ball-input to eq:lt:ball-tail. *)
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
  SelectionInteger ConfigurationEstimates LocalConfiguration
  BaseDilation DilationBall DilationJacobian DilationMetric DilationChart DilationRoom DilationFamily
  DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FixedChartConfiguration.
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
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (j q : nat) (C0 h0 : R).
Variables (G0 : R) (qp : (0 < q)%N).
Local Notation B0' := (@metric_open_ball R Y).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation closed := (@metric_closed_ball R Y).
Local Notation law := (aer_local_configuration_law n m k A0 L0 j C0 h0 G0 qp).

(** Source for [aer_fixed_chart_law]: blueprint lt:config,
    eq:lt:config-moment and eq:lt:config-sup. The enlargement
    is 32. The scalar estimate is used at radius 8r. *)
Definition aer_fixed_chart_law (Cp Cb : R -> R) (delta0 C1 t0 : R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (W1 : set X) (Z0 : E -> Hom E (R_n R j))
    (DZ : E -> Hom E (Hom E (R_n R j)))
    (W : set X) (A : set Y) (phi : E -> T) (psi : Y -> X)
    (C : E -> Hom E T) (M0 : T -> Hom T E) (a : Y) (r d L : R),
  let patch := (fun z => psi @` (B0' a z)) in
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  norm_class GT GO A M0 1%N ->
  (forall y, W y -> has_norm_differential N NT W phi y (C y)) ->
  (forall x, A x -> has_norm_differential NT N A psi x (M0 x)) ->
  open W -> closed a (32*r) `<=` A ->
  aer_base_metric_bounds A M0 (closed a (32*r)) (8*r) A0 L0 ->
  8*r <= L0 -> 0 <= L -> 4*L*h0 <= 1 ->
  aer_base_room S W phi psi V Z0 a (2*r) h0 G0 L ->
  aer_selection_frame S curved W1 Z0 DZ C0 (patch (8*r)) ->
  let c := aer_dilation_chart a (8*r) A M0 W phi psi C in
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

(** Source for [aer_fixed_chart_application]: blueprint lt:config,
    eq:lt:ball-input. The closed ball of radius 32r contains
    the compact sets for the scalar and configuration estimates. *)
Lemma aer_fixed_chart_application (Cp Cb : R -> R) (delta0 C1 t0 : R) :
  0 < h0 -> law Cp Cb delta0 C1 t0 ->
  aer_fixed_chart_law Cp Cb delta0 C1 t0.
Proof.
move=> hp result S U tube Xi D curved V P W1 Z0 DZ W A phi psi C M0 a r d L patch
  geo chart cm dc dm ow za bounds sl ln small base frame c known rp range0 F proj defect.
have e8 : 8*r = 4*(2*r) by rewrite mulrA -natrM.
have e32 : 32*r = 4*(4*(2*r)) by rewrite -e8 mulrA -natrM.
have sp := mulr_gt0 (ltr0n R 2) rp.
have qa := za.
rewrite e32 in za bounds; rewrite e8 in bounds sl.
have fam := aer_dilation_family tube chart cm dc dm ow za bounds sp sl base ln hp small.
have top := aer_dilation_enlarged chart cm dc dm ow za bounds sp sl.
rewrite -e32 -e8 in top.
have cq := @euclidean_closed_metric_ball_compact R m a (32*r).
have oq : B0' a (8*r) `<=` closed a (32*r).
  move=> x hx; apply: (le_trans (ltW hx)).
  by rewrite ler_pM2r // ler_nat.
exact (@result S U tube Xi D curved V P W1 Z0 DZ W A phi psi (closed a (32*r))
  a r d c geo chart cq qa oq fam frame top known rp range0 defect).
Qed.

(** Source for [aer_lemma_2_7_chart]: blueprint lt:config.
    All geometric estimates are on the original chart.
    The two functions of the exponents are chosen first. *)
Theorem aer_lemma_2_7_chart :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 ->
  0 <= C0 -> 0 < h0 -> 0 <= G0 ->
  exists Cp Cb : R -> R, forall delta0 : R, 0 < delta0 ->
    exists C1 t0 : R, [ /\ 0 < C1, 0 < t0 &
      aer_fixed_chart_law Cp Cb delta0 C1 t0 ].
Proof.
move=> md kn ap lp cn hp gn.
have [Cp [Cb choices]] := aer_lemma_2_7 j qp md kn ap lp cn hp gn.
exists Cp,Cb=> delta0 dp.
have [C1 [t0 [cp tp result]]] := choices _ dp.
exists C1,t0; split=> //.
exact (aer_fixed_chart_application hp result).
Qed.
End FixedChartConfiguration.
