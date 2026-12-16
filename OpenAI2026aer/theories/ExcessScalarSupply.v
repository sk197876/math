(** OpenAI (2026), Lemma 5.2.
    Apply the scalar estimate on the physical chart to the
    cells used in the Gaussian upper bound. *)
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

From OpenAI2026aer Require Import SeparationConfiguration ListMatching SeparationDilation
  SeparationScalarTransfer SeparationPatchMass SeparationPatchScale
  SeparationScalarChart SeparationRules SeparationAllowance SeparationAccuracy SeparationDepth
  SeparationEnvelope ExcessCellCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessScalarSupply.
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
Variables (L t0 r : R).
Hypotheses (ow : open W) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation loss := (K+A0*(8*L)).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).


Variables (a : T) (q : nat) (rho sigma : set Y -> \bar R).
Hypothesis rp : 0 < r.
Local Notation map0 := (aer_base_dilation a r).
Local Notation back := (aer_base_inverse a r).
Local Notation pull M := (measure_pushforward (back : Y -> Y) M).
Local Notation P1 := (pull (coord (proj tilt))).
Local Notation Q1 := (pull (coord (proj ref))).
Local Notation total := (fun Y0 => (sigma Y0+P1 Y0+Q1 Y0)%E).
Local Notation sum0 := (fun Y0 => (rho Y0+coord (proj tilt) Y0+coord (proj ref) Y0)%E).
Local Notation cost := (K+A0*((8+4*q%:R)*L)+1).
Hypotheses (domain : map0 @` cb 0 (4*1)%R `<=` Q) (var : tv q rho)
  (transfer : forall Y0, sigma Y0 = rho (map0 @` Y0)) (ln : 0 <= L).

Local Notation exp0 := (@RealExponential.exponential R).

(** Source for [aer_excess_scalar_supply]: blueprint
    eq:ex:maximiser-bounds and eq:ex:derivatives.
    The tolerance on a twentyfold enlargement is fixed
    by the initial level. The threshold is independent
    of the chart and of the cell radius. *)
Theorem aer_excess_scalar_supply :
    forall (b s T0 : R),
      let e := exp0 (-(b^+2/2)) in
      0 <= e <= t0 -> e/low <= 1/4 -> loss*e/low*(1+q%:R) <= 1/4 ->
      0 < s -> 1 <= T0 -> 2*T0*s <= 1 ->
      let h := s/(40*T0) in
      forall x, mdist (0 : Y) x <= 2*1 ->
      ((R0 r)%:E * total (cb x (20*h)%R) <= (exp0 (-(b^+2/2))*h^+m)%:E)%E ->
      ((R0 r)%:E * total (cb x h) <=
        cost%:E * ((R0 r)%:E * (P1 (cb x (20*h)%R) + Q1 (cb x (20*h)%R))))%E.
Proof.
have guard : (2:R)*1+1 <= 4*1 by lra.
move=> b s T0 e tiny gap err sp t1 room h x near bound.
have [hp _ size dil _] := @aer_excess_cell_radius R T0 s sp t1.
have fit : 20*h <= 1.
  apply: (le_trans size); apply: (le_trans dil); apply: (le_trans _ room).
  by rewrite -mulrA; apply: (ler_peMl (le_trans (ltW sp) dil)); rewrite ler1n.
have large : 5*(r*h) <= r.
  rewrite mulrCA; have le : 5*h <= 1.
    by apply: (le_trans _ fit); apply: (ler_wpM2r (ltW hp)); rewrite ler_nat.
  by apply: le_trans (ler_wpM2l (ltW rp) le) _; rewrite mulr1.
have inside : cb (map0 x) (20*(r*h)) `<=` Q.
  rewrite mulrCA -(@aer_separation_dilation_closed R m a r rp).
  move=> y [z hz eqn]; apply: domain; exists z=> //.
  apply: (le_trans (metric_triangle (0 : Y) x z)).
  apply: (le_trans (lerD near hz)); apply: (le_trans (lerD (lexx _) fit)).
  exact guard.
have strict : ((R0 r)%:E * total (cb x (20*h)%R) <=
    (exp0 (-(b^+2/2))*h^+m*1)%:E)%E by rewrite mulr1.
apply: (@aer_separation_scalar_transfer R m a r rp rho sigma
  (coord (proj tilt)) (coord (proj ref)) P1 Q1 transfer erefl erefl
  x h (exp0 (-(b^+2/2))) 1 cost strict).
rewrite mulr1.
exact (@aer_separation_scalar_chart R n m k A0 L0 S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r (r*h) ow large rl
  bounds law ap (mulr_gt0 rp hp) q rho (map0 x) (exp0 (-(b^+2/2))) var inside ln tiny gap err).
Qed.
End ExcessScalarSupply.
