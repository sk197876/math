(** OpenAI (2026), Lemma 6.2. The physical estimate inside one band. *)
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
  SelectionBounds ProjectedBorel ContactCombination WeightedImage FluxPatchCriterion FluxMomentBound FluxPatchPrices
  FluxRadius FluxPlacement FluxPlacementBalls FluxPatchRoom FluxLiftPrice
  ContactPlacement ContactWeight FluxWindow FluxUnitScale FluxPatchHeight FluxBandPrices FluxWitnessControl
  FluxMomentBound ContactBorelSource GaussianCutoff ExcessWitness GridReverse.
From Federer Require Import MeasureSupport CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxBandControl.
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
Variables (B0 t0 l : R).
Hypotheses (rl : l <= L0)
  (bounds : aer_base_metric_bounds A M0 Q l A0 L0)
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
Variables (rho : set Y -> \bar R) (y x : Y) (s T1 eps level t : R) (i i1 : nat).
Variable f : Y -> line.
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation Q0 := ((unit : Y -> Y) @` Q).
Local Notation phi0 := (fun z0 : E => unit (phi z0)).
Local Notation psi0 := (fun z0 : T => psi (dil z0)).
Local Notation back := (aer_chart_lift phi0 psi0 Q0).
Local Notation price := ((l^+m)^-1).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation centre := (x-shift).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation tr := (@aer_flux_translate R m y l).
Local Notation G := (@aer_flux_return R m y l).
Local Notation gauss := (@aer_gaussian R Y x s m).
Local Notation kernel := (fun w : X => price*(back f (p w)* gauss (tr (phi (p w))))).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation L := (pow T1 eps).
Local Notation M1 := (@aer_flux_window R L).
Local Notation height := (m%:R*40:R).
Local Notation A1 := (80*(height+1)).
Local Notation u := (2*(height+1)* M1).
Local Notation J0 := (A1* M1).
Local Notation large := (cb x (J0* s)).
Local Notation a := (G x).
Local Notation r := (l*(u* s)).
Local Notation v := (5* r/8).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation z := (Num.sqrt (exp0 (-level))).
Local Notation inner := (cb x (height*(M1* s))).
Local Notation region := (p @^-1` (psi @` (G @` inner))).
Local Notation full := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation local0 := (carrier `&` (p @^-1` full)).
Local Notation H0 := ((2:R)*64^+m).
Local Notation placed := (@aer_flux_placed R m y l).
Local Notation mu := (placed (total rho)).

Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation N0 := (placed (coord nu)).
Local Notation push := (fun nu0 : set Y -> \bar R => measure_pushforward (unit : Y -> Y) nu0).
Local Notation gg t1 := (aer_local_gaussian centre t1 f).
Local Notation val0 := (@radon_value R Y).
Local Notation tilt0 t1 := (price* val0 (push (coord (proj tilt))) (gg t1)).
Local Notation witness := (@aer_excess_flux_witness R m n S U Q0 phi0 psi0 k
  tube V j l centre s price f g).
Local Notation d0 := (((i.+1+5)*7)%N).
Local Notation k0 := ((i1+i1+10+4+2)%N).

(** Source for [aer_flux_band_control]: blueprint pk:reverse.
    The price list is uniform in the centre and the
    radius. The exception set is removed separately
    in every cube that meets the size conditions. *)
Theorem aer_flux_band_control (K1 L2 : R) (i2 : nat) :
    0 < l -> cb y (4* l) `<=` Q -> mdist mid x <= 1 ->
    0 < s -> J0* s <= 1 -> T1 <= level ->
    tv q rho -> is_measure rho -> is_measure (total rho) ->
    @aer_contact_finite_measure R Y mu ->
    (mu large <= (L* exp0 (-level)* s^+m)%:E)%E ->
    (forall H1, H1 `<=` cb mid (4*1) -> (N0 H1 <= L%:E * vol H1 + mu H1)%E) ->
    aer_base_room S W phi psi V Z0 a (2* v) h0 G0 L1 ->
    aer_selection_frame S curved W1 Z0 DZ C2 (patch a (5* r)) ->
    (forall x y, local0 x -> local0 y -> mdist (p x) (p y) <= 64* mdist x y) ->
    2 < t <= 3 -> m%:R*(1/2-1/t) < 1 -> delta <= 1/2 ->
    continuous f -> (forall b, 0 <= f b <= 1) -> (forall b, cb 0 2 b -> f b = 1) ->
    (forall b, ~ Q0 b -> f b = 0) ->
    40* A1^+2 <= i%:R -> (d0+10)%:R <= (t-2)* i1%:R ->
    @aer_flux_band_prices R m q low top loss C1 (Cp t) t0 tc K1 L2 i2 i1 T1 L ->
    tilt0 (2* s) <= L2* pow 2 (K1-2)* exp0 (-level) ->
    witness (L^+2* exp0 (-level)) (exp0 (-level)/L) ->
    @aer_grid_reverse R m mu T1 eps k0 x (M1* s) level.
Proof.
move=> lp room near sp small order var mr mm fm mass area base frame
  lip range lim half cont cf flat off rate jump prices double hit.
have [size width [big m1] _ [high fee] [peak0 charge] [cost _]
  budget [tight dim] tol] := prices.
have [tiny [e1 bound test gap top0]] := tol level order.
have p0 := real_exponential_positive (@RealExponential.laws R) (-level).
have zp : 0 < z by rewrite sqrtr_gt0.
have zz : z^+2 = exp0 (-level) := sqr_sqrtr (ltW p0).
have ready := (andP size).1.
have eight := le_trans (ltac:(by rewrite ler_nat) : (8:R) <= 16) ready.
have source := @aer_flux_patch_height R n m k A0 L0 S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm ow ap B0 t0 l rl bounds law
  j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ cfg ln ln1 lh
  rho y x s L z t i f lp room near sp m1 small zp var mm.
rewrite zz in source.
have moment := source bound test gap top0 mass base frame lip eight cost range lim
  half cf flat big peak0 rate charge e1 budget tight dim.
have hn := mulr_ge0 (ler0n R m) (ler0n R 40).
have [short close _ _ _] := @aer_flux_radius_room R height M1 hn m1 l s lp sp small.
have sub : inner `<=` large.
  have [_ eqn _ _ _] := @aer_flux_radius_bounds R height M1 hn m1.
  have up := @aer_flux_radius_inner R height M1 hn m1.
  have rad : height*(M1* s) <= J0* s.
    rewrite [height*_]mulrA (ler_pM2r sp) -eqn.
    exact (le_trans up (ler_peMl (le_trans (mulr_ge0 hn (le_trans ler01 m1)) up)
      (ler1n R 40))).
  by move=> b hb; exact (le_trans hb rad).
have cap := le_trans (measure_mono (aer_contact_is_measure fm) sub) mass.
exact (@aer_flux_witness_control R n m k S U tube Xi D curved V P W A Q phi psi
  geo chart cq qa y l lp x s f j g rho T1 eps room t K1 L2 level z i1 d0
  sp near short close mr fm cont cf off ready big m1 (andP range).1 zp zz jump
  tiny high fee cap area moment double hit).
Qed.
End FluxBandControl.
