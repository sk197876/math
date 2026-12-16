(** OpenAI (2026), Corollary 2.8. The estimates on a single
    admissible dilation. *)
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

From OpenAI2026aer Require Import ListMomentComparison DilationRoot DilationWidth
  DilationLists ListContinuity IntegralCauchy FixedChartConfiguration
  DilationTransport DilationMass.
From Federer Require Import MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationSelection.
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
Variables (j : nat) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).
Variables (q : nat) (qp : (0 < q)%N) (psi : Y -> X) (a : Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch r := (psi @` (ob a r)).
Local Notation region r := (p @^-1` (patch r)).
Local Notation supp := (U `&` measure_support weight).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation pow := (@real_power R).
Local Notation dist u x := (aer_list_distance qp u (g x)).
Local Notation sup0 := (aer_configuration_sup S V Z0 qp psi a).
Local Notation moment := (aer_configuration_moments S V Z0 qp psi a).
Variables (W : set X) (A : set Y) (phi : E -> T)
  (C : E -> Hom E T) (M0 : T -> Hom T E) (h0 G0 L : R).
Local Notation ch r := (aer_dilation_chart a r A M0 W phi psi C).
Local Notation top r := (cb a (32*r)).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation low := (A0^-1*omega).
Local Notation upper := (A0*omega).
Local Notation m0 B0 := (q%:R*upper+(K+A0*((8+4*q%:R)*B0))).

(** Source for [aer_dilation_input]: blueprint eq:lt:polynomial-dilation.
    Use the chart hypotheses of Lemma 2.7 at radius r. The
    propagated integer is specified by the selection on the
    eightfold enlargement. The defect is normalised by r^m. *)
Definition aer_dilation_input (r d : R) :=
  top r `<=` A /\
  aer_base_metric_bounds A M0 (top r) (8*r) A0 L0 /\
  8*r <= L0 /\
  aer_base_room S W phi psi V Z0 a (2*r) h0 G0 L /\
  aer_selection_frame S curved W1 Z0 DZ C0 (patch (8*r)) /\
  (exists e B1, aer_selected_patch k A0 S V P (ch (8*r)) (8*r) e B1 q) /\
  (tau (patch (32*r)) <= (d*r^+m)%:E)%E.
Local Notation ready := aer_dilation_input.
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z))
  (ow : open W) (ap : 0 < A0).
Variables (B0 ts tc delta C1 : R) (Cp Cb : R -> R).
Local Notation M1 := (aer_dilation_mass_constant m k A0 q B0).
Local Notation threshold := (Num.min 1 (Num.min ts tc)).
Local Notation width r d := (C1*r*Num.sqrt d).
Local Notation result r d u := [ /\
  maj (patch r) u (width r d) delta,
  moment d r u Cp & sup0 d r u Cb ].
Hypotheses (bn : 0 <= B0) (law : aer_patch_count_law n m k A0 L0 B0 ts)
  (config : aer_fixed_chart_law n m k A0 L0 j C0 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= L) (lh : 4*L*h0 <= 1).

(** Source for [aer_dilation_selection]: blueprint eq:lt:polynomial-dilation.
    Apply Lemma 2.7 with the same comparison proportion on
    every dilation. *)
Theorem aer_dilation_selection (r d : R) :
  0 < r -> 0 <= d <= threshold -> ready r d ->
  exists v : listQ, result r d v.
Proof.
move=> rp /andP[dn low0] [za [bounds [sl [room [frame [known defect]]]]]].
have dt : 0 <= d <= tc by rewrite dn; rewrite !le_min in low0; move: low0=> /andP[_ /andP[_ ->]].
have eq : 4*(2*r) = 8*r by rewrite mulrA -natrM.
have many : aer_enlarged_integer k A0 q S V P psi a (2*r) (ch (8*r)).
  left; by rewrite eq.
exact (@config S U tube Xi D curved V P W1 Z0 DZ W A phi psi C M0 a r d L
  geo chart cm dc dm ow za bounds sl ln lh room frame many rp dt defect).
Qed.

(** Source for [aer_dilation_bounds]: blueprint eq:lt:polynomial-dilation.
    Keep the mass and volume estimates separate. The first is
    for the varifold, the second for the reference measure. *)
Theorem aer_dilation_bounds (r d : R) :
  0 < r -> 0 <= d <= threshold -> ready r d ->
  [ /\ (nu (patch r) <= (M1*r^+m)%:E)%E,
    ((low*r^+m)%:E <= Ha (patch r) <= (upper*r^+m)%:E)%E,
    borel_set (patch r : set X) &
    (forall x, U x -> {for x, continuous p}) /\
    (forall x, U x -> {for x, continuous (g : X -> Z)}) ].
Proof.
move=> rp /andP[dn low0] [za [bounds [sl [room [frame [known defect]]]]]].
rewrite !le_min in low0; have /andP[d1 /andP[dt _]] := low0.
have [vol bi] := aer_dilation_volume chart cm dc dm ow ap rp za bounds sl.
split=> //; last exact (aer_selection_coordinates tube geo frame).
exact (aer_dilation_mass qp geo chart cm dc dm ow ap bn law rp dn dt d1 za bounds sl known defect).
Qed.
End DilationSelection.
