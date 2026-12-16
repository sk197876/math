(** OpenAI (2026), Section 5.4. Configuration estimates on the physical chart. *)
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

From Federer Require Import RadonBorelRegularity MetricClosedBalls
  MeasureScaleBorelRegular RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import MassVariation TotalVariation DilationVariation
  DilationMeasure CoordinateBorel GaussianRadius GaussianKernel GaussianCover.

From OpenAI2026aer Require Import PatchVariation ChartVariation.
From mathcomp Require Import finmap cardinality.

From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  CompactCoordinates SeparationInteger ContactMassOrder SeparationSelection FixedChartConfiguration DilationRoom ConfigurationEstimates.

From OpenAI2026aer Require Import SeparationConfiguration SeparationPatchMass
  SelectionBounds ProjectedBorel ContactCombination WeightedImage FluxPatchVolume.
From OpenAI2026aer Require Import ExcessConfigurationPatch ExcessConcentric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationLaw.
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
Local Notation K := (M*(1+M* k^+2)).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)* factor)).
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
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Local Notation ch y r := (aer_dilation_chart y r A M0 W phi psi C0).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).

Hypotheses (ow : open W) (ap : 0 < A0).
Local Notation low := (A0^-1* euclidean_unit_ball_volume R m).
Local Notation top := (A0* euclidean_unit_ball_volume R m).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).
Local Notation total rho := (@aer_contact_total R Y rho (coord (proj tilt)) (coord (proj ref))).

Variables (B0 t0 r : R).
Hypotheses (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 B0 t0).
Local Notation loss := (K+A0*(8* B0)).
Variables (j q : nat) (qp : (0 < q)%N) (C1 delta tc C2 h0 G0 L1 : R)
  (Cp Cb : R -> R) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (cfg : aer_fixed_chart_law n m k A0 L0 j C2 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= B0) (ln1 : 0 <= L1) (lh : 4* L1* h0 <= 1).
Variable rho : set Y -> \bar R.

Local Notation good a := (@aer_excess_concentric R n m U V p P j q g Ha
  low top delta [the metricType R of Y] psi a).

(** Source for [aer_excess_configuration]: blueprint ex:initialization
    and eq:ex:rough-height. In particular the list that
    enters the support estimate also controls the moment. *)
Record aer_excess_configuration (a : Y) (v d : R) (u : listQ) : Prop := {
  aer_excess_configuration_majority : maj (patch a v) u (C1*v*Num.sqrt d) delta;
  aer_excess_configuration_moments : aer_configuration_moments S V Z0 qp psi a d v u Cp;
  aer_excess_configuration_height : aer_configuration_sup S V Z0 qp psi a d v u Cb;
  aer_excess_configuration_mass : exists b w : R,
    let region := p @^-1` (patch a v) in
    [ /\ Ha (patch a v) = b%:E, low*v^+m <= b <= top*v^+m,
      measure_measurable weight region, weight region = w%:E &
      0 <= w <= d*(v/2)^+m+q%:R*b ]
}.

(** Source for [aer_excess_configuration_list]: blueprint ex:barrier. *)
Lemma aer_excess_configuration_list a v d u :
    aer_excess_configuration a v d u -> good a v u (C1*v*Num.sqrt d).
Proof.
by move=> [hit _ _ [b [w [vol size0 _ _ _]]]]; split=> //; exists b.
Qed.

Variable d0 : R.

(** Source for [aer_excess_configuration_law]: blueprint eq:ex:dilations
    and ex:initialization. The centre and radius may vary
    in the compact set as the threshold varies. *)
Definition aer_excess_configuration_law :=
  forall (a : Y) (v d : R),
    0 < v -> 32*v <= r -> cb a (32*v) `<=` Q -> 0 <= d <= d0 ->
    (total rho (cb a (32*v)) <= (d*(v/2)^+m)%:E)%E ->
    exists u, aer_excess_configuration a v d u.

(** Source for [aer_excess_configuration_supply]: blueprint ex:initialization
    and eq:ex:rough-height. The configuration estimate of
    Lemma 2.7 is applied with the original scale r as its
    upper bound for the coordinate comparison. *)
Theorem aer_excess_configuration_supply :
    tv q rho ->
    (forall d, 0 <= d <= d0 -> let e := d/2^+m in
      [ /\ 0 <= e <= t0, e/low <= 1/4, loss*e/low*(1+q%:R) <= 1/4 & d <= tc ]) ->
    (forall a v, 0 < v -> 32*v <= r -> cb a (32*v) `<=` Q ->
      aer_base_room S W phi psi V Z0 a (2*v) h0 G0 L1) ->
    (forall a v, 0 < v -> 32*v <= r -> cb a (32*v) `<=` Q ->
      aer_selection_frame S curved W1 Z0 DZ C2 (patch a (8*v))) ->
    aer_excess_configuration_law.
Proof.
move=> var scales base frame a v d vp tight fit small budget.
have [first second third last] := scales d small.
have vr : 8*v <= r by lra.
have [u [b [w [hit moments support [vol size0] [meas [mass bound]]]]]] :=
  @aer_excess_configuration_patch R n m k A0 L0 S U tube Xi D curved V P
    W A Q phi psi M0 C0 geo chart cq qa cm dc dm ow ap B0 t0 r v vr rl bounds law
    vp j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ cfg ln ln1 lh rho a d var
    fit (andP small).1 first second third last budget (base a v vp tight fit)
    (frame a v vp tight fit).
by exists u; constructor=> //; exists b,w; split.
Qed.
End ExcessConfigurationLaw.
