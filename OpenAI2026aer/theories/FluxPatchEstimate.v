(** OpenAI (2026), Lemma 6.2. Moment of the multiplier on the physical patch. *)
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
  SelectionBounds ProjectedBorel ContactCombination WeightedImage FluxPatchVolume FluxPatchList FluxMomentBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPatchEstimate.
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
Variables (B0 t0 r l : R).
Hypotheses (large : 5* l <= r) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 B0 t0) (lp : 0 < l).
Local Notation s := (5* l).
Local Notation v := (s/8).
Local Notation loss := (K+A0*(8* B0)).
Variables (j q : nat) (qp : (0 < q)%N) (C1 delta tc C2 h0 G0 L1 : R)
  (Cp Cb : R -> R) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (cfg : aer_fixed_chart_law n m k A0 L0 j C2 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= B0) (ln1 : 0 <= L1) (lh : 4* L1* h0 <= 1).
Variables (rho : set Y -> \bar R) (a : Y) (e : R).
Local Notation d := (2^+m* e).
Local Notation area := (patch a v).
Local Notation region := (p @^-1` area).
Variables (L z D0 X0 t : R) (i i0 : nat).
Local Notation full := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation local0 := (carrier `&` (p @^-1` full)).
Local Notation power := (@real_power R).
Local Notation H0 := ((2:R)*64^+m).

(** Source for [aer_flux_patch_estimate]: blueprint pk:reverse.
    The two losses containing the Lipschitz constant
    concern the matching radius and the distance moment,
    respectively. Both estimates use the one list chosen
    on the whole comparison patch. *)
Theorem aer_flux_patch_estimate (kernel : X -> R) (Z : set X) :
    tv q rho -> cb a (20* l) `<=` Q -> 0 <= e <= t0 ->
    e/low <= 1/4 -> loss* e/low*(1+q%:R) <= 1/4 -> 2^+m* e <= tc ->
    (total rho (cb a (20* l)) <= (e* l^+m)%:E)%E ->
    aer_base_room S W phi psi V Z0 a (2* v) h0 G0 L1 ->
    aer_selection_frame S curved W1 Z0 DZ C2 (patch a s) ->
    (forall x y, local0 x -> local0 y -> mdist (p x) (p y) <= 64* mdist x y) ->
    8 <= L -> 2* H0 <= L -> (i+5 <= i0)%N -> 0 < z -> 0 < X0 -> 0 <= D0 ->
    2 < t <= 3 -> m%:R*(1/2-1/t) < 1 -> delta <= 1/2 ->
    Z `<=` region ->
    (forall x, 0 <= kernel x <= L/X0) ->
    (forall b, low* v^+m <= b -> forall x, area (p x) -> 1 <= L^+i* b* kernel x) ->
    v^+m <= L^+i0* X0 ->
    e* l^+m+q%:R*(top* v^+m) <= L^+i0* X0 ->
    D0*(C1* v* Num.sqrt d) <= L^+(i+4)* z ->
    D0*(Cp t* v* Num.sqrt d) <= L^+i0* z ->
    @aer_flux_moment_bound R n m U V j g L z D0 kernel Z t (i0*7).
Proof.
move=> var room small test gap high cap base frame lip size cost order zp xp dn
  /andP[t2 t3] lim half sub peak floor vol budget tight dim.
have [u [b [w [hit mom [area0 /andP[blo bhi]] ma [value /andP[wn whi]]]]]] :=
  @aer_flux_patch_list R n m k A0 L0 S U tube Xi D curved V P W A Q phi psi M0 C0
    geo chart cq qa cm dc dm ow ap B0 t0 r l large rl bounds law lp j q qp
    C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ cfg ln ln1 lh rho a e
    var room small test gap high cap base frame.
have [c [ip cn root]] := mom t t2 lim.
have vp := divr_gt0 (mulr_gt0 (ltr0n R 5) lp) (ltr0n R 8).
have p0 : 0 < low := mulr_gt0 (ltac:(by rewrite invr_gt0) : 0 < A0^-1)
  (euclidean_unit_ball_volumeE R m).2.
have bp := lt_le_trans (mulr_gt0 p0 (exprn_gt0 m vp)) blo.
have [_ [_ [_ [_ [_ [integral [station [proper smooth]]]]]]]] := geo.
have full0 : full `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have sub0 : area `<=` full.
  have vl : v <= l by rewrite ler_pdivrMr // [l*8]mulrC (ler_pM2r lp) ler_nat.
  move=> _ [x hx <-]; exists x=> //; apply: room.
  exact (le_trans (le_trans (ltW hx) vl) (ler_peMl (ltW lp) (ler1n R 20))).
have mass : w <= L^+i0* X0.
  apply: (le_trans whi); apply: le_trans budget.
  by rewrite lerD2l; exact (ler_wpM2l (ler0n R q) bhi).
have pos := lt_trans (ltr0n R 2) t2.
exact (@aer_flux_moment_on_patch R n m U V p P S full (aer_tube_open tube) integral
  station proper (aer_chart_compact_image chart cq qa) full0 lip j q g L z
  (C1* v* Num.sqrt d) delta b D0 area u kernel qp Z i i0 X0 d v w t (Cp t) c
  size cost order zp bp sub0 sub area0 half hit dn tight peak (floor b blo) xp vp
  (introT andP (conj pos t3)) vol wn mass ma value dim cn root ip).
Qed.
End FluxPatchEstimate.
