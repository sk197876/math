(** OpenAI (2026), Section 5. Joint configurations on concentric patches. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationPatch.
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

Variables (B0 t0 r v : R).
Hypotheses (large : 8*v <= r) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 B0 t0) (vp : 0 < v).
Local Notation loss := (K+A0*(8* B0)).
Variables (j q : nat) (qp : (0 < q)%N) (C1 delta tc C2 h0 G0 L1 : R)
  (Cp Cb : R -> R) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (cfg : aer_fixed_chart_law n m k A0 L0 j C2 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= B0) (ln1 : 0 <= L1) (lh : 4* L1* h0 <= 1).
Variables (rho : set Y -> \bar R) (a : Y) (d : R).
Local Notation e := (d/2^+m).
Local Notation area := (patch a v).
Local Notation region := (p @^-1` area).

(** Source for [aer_excess_configuration_patch]: blueprint ex:initialization
    and eq:ex:rough-height. The moment, support estimate,
    volume bounds and majority condition refer to the
    same list on the ball of physical radius v. *)
Theorem aer_excess_configuration_patch :
    tv q rho -> cb a (32*v) `<=` Q -> 0 <= d -> 0 <= e <= t0 ->
    e/low <= 1/4 -> loss*e/low*(1+q%:R) <= 1/4 -> d <= tc ->
    (total rho (cb a (32*v)) <= (d*(v/2)^+m)%:E)%E ->
    aer_base_room S W phi psi V Z0 a (2*v) h0 G0 L1 ->
    aer_selection_frame S curved W1 Z0 DZ C2 (patch a (8*v)) ->
    exists (u : listQ) (b w : R),
      [ /\ maj area u (C1*v*Num.sqrt d) delta,
        aer_configuration_moments S V Z0 qp psi a d v u Cp,
        aer_configuration_sup S V Z0 qp psi a d v u Cb,
        Ha area = b%:E /\ low*v^+m <= b <= top*v^+m &
        measure_measurable weight region /\
        weight region = w%:E /\ 0 <= w <= d*(v/2)^+m+q%:R*b ].
Proof.
move=> var room dn small test gap high cap base frame.
pose l := 8*v/5.
have vs : v <= l by move: vp; rewrite /l; lra.
have lp := lt_le_trans vp vs.
have sf : 5* l = 8*v by rewrite /l; field.
have eqn : 20* l = 32*v by rewrite /l; field.
have inside : cb a (20* l) `<=` Q by rewrite eqn.
have en := (andP small).1.
have price : d*(v/2)^+m <= e* l^+m.
  rewrite exprMn exprVn [v^+m*(2^+m)^-1]mulrC mulrA.
  exact (ler_wpM2l en (lerXn2r m (ltW vp) (ltW lp) vs)).
have budget : (total rho (cb a (20* l)) <= (e* l^+m)%:E)%E.
  by rewrite eqn; apply: (le_trans cap); rewrite lee_fin.
have [fit vr energy] := @aer_separation_patch_mass R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart qa l lp q rho a e var inside budget.
have val : 2^+m*e = d.
  by rewrite mulrCA mulfV ?exprn_neq0 ?pnatr_eq0 // mulr1.
have t0s : 5* l <= r by rewrite sf.
have radius : 5* l/8 = v by rewrite sf; field.
have data := @aer_separation_configuration R n m k A0 L0 S U
  tube Xi D curved V P W A Q phi psi M0 C0 geo chart cq qa cm dc dm B0 t0 r l
  ow t0s rl bounds law ap lp j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ
  cfg ln ln1 lh rho a e var fit small test gap.
rewrite val radius sf in data; rewrite sf in energy.
have [u [hit moments support]] := data high vr energy base frame.
have vl : v <= r by apply: (le_trans _ large); exact (ler_peMl (ltW vp) (ler1n R 8)).
have sub : cb a (4*v) `<=` Q.
  by move=> y hy; apply: room; apply: (le_trans hy); apply: ler_wpM2r; [exact (ltW vp)|rewrite ler_nat].
have [b [value size0]] := @aer_flux_patch_volume R n m A0 L0 S W A Q phi psi M0 C0
  chart qa cm dc dm ow ap a r v vp vl rl bounds sub.
have in0 : ob a v `<=` Q.
  move=> y hy; apply: room; apply: (le_trans (ltW hy)).
  exact (ler_peMl (ltW vp) (ler1n R 32)).
have [mn [rn [mh [rh tv0]]]] := var.
have mr := aer_total_measure tv0.
have bound : (rho (ob a v) <= (d*(v/2)^+m)%:E)%E.
  have full := @aer_separation_patch_mass R n m k S U tube Xi D curved V P
    W A Q phi psi geo chart qa l lp q rho a (d*(v/2)^+m / l^+m) var inside.
  rewrite divfK ?(gt_eqF (exprn_gt0 m lp)) // eqn in full.
  have [_ first _] := full cap.
  apply: (le_trans _ first); apply: (measure_mono mr).
  by move=> y hy; exact (lt_le_trans hy vs).
have [mw [w [mass small0]]] := @aer_flux_patch_weight R n m k S U tube Xi D
  curved V P W A Q phi psi geo chart cq qa q rho a v b (d*(v/2)^+m) var in0 value bound.
by exists u,b,w; split.
Qed.
End ExcessConfigurationPatch.
