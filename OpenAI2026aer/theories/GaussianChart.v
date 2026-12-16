(** OpenAI (2026), Corollary 2.8. The estimate for the actual
    projected mass excess on the fixed base chart. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianChart.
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
Variable q : nat.
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (x : Y) (s t : R).
Local Notation r := (aer_gaussian_radius x s).
Local Notation h y := (r y/4).
Local Notation I := (cb x (t*s)).
Local Notation O := (cb x ((t+1)*s)).
Local Notation G := (aer_gaussian x s m).
Local Notation wt eta := (measure_with_density eta (real_total_integrand G)).
Local Notation exp := (@RealExponential.exponential R).
Hypotheses (ow : open W) (sp : 0 < s) (sl : s <= L0)
  (oq : O `<=` Q) (bounds : aer_base_metric_bounds A M0 Q s A0 L0).
Variables (rho : set Y -> \bar R) (L t0 : R).
Local Notation loss := (K+A0*((8+4*q%:R)*L)).
Hypotheses (tv : aer_chart_variation S V Q phi psi q rho)
  (law : aer_patch_count_law n m k A0 L0 L t0).
Local Notation ready := (fun y : Y =>
  (((R0 (h y))%:E * tau (patch y (r y)) <= t0%:E)%E /\
   exists e B1, aer_selected_patch k A0 S V P (ch y (h y)) (h y) e B1 q)).

(** Source for [aer_gaussian_chart_ball]: blueprint eq:lt:weighted-scalar.
    The local estimate uses the quarter ball and measures the
    defect on the whole enlargement. *)
Lemma aer_gaussian_chart_ball (y : Y) :
  I y -> ready y -> (rho (ob y (h y)) <= loss%:E * coord tau (ob y (r y)))%E.
Proof.
move=> iy [small prop].
have [rp rs] := andP (aer_gaussian_radius_range x sp y).
have hp : 0 < h y by rewrite divr_gt0.
have four : 4*h y = r y by field.
have hs : h y <= s.
  apply: (le_trans _ rs); rewrite ler_pdivrMr //.
  by apply: ler_peMr (ltW rp) _; rewrite ler1n.
have inc : cb y (r y) `<=` Q := subset_trans (aer_gaussian_enclosure sp iy) oq.
have sub : ob y (r y) `<=` Q by move=> z hz; exact (inc _ (ltW hz)).
have room : cb y (4*h y) `<=` Q by rewrite four.
have sys := aer_dilation_selection_chart hp chart cm dc dm ow qa bounds hs sl room.
rewrite (aer_coordinate_patch chart qa tau sub).
destruct tv as [mn [rn [mm [rm var]]]].
have bound := aer_patch_defect chart qa var geo law hp room sys.
by rewrite four in bound; exact (bound tube small prop).
Qed.
Local Notation disjoint J := (forall y z, J y -> J z -> y != z ->
  forall w, cb y (r y/24) w -> cb z (r z/24) w -> False).
Local Notation covers J := (forall z, I z -> exists y, J y /\ ob y (h y) z).

(** Source for [aer_gaussian_chart_sum]: blueprint eq:lt:weighted-scalar.
    The hypotheses on defect and integer are needed only at the
    selected centres of the covering family. *)
Theorem aer_gaussian_chart_sum (J0 : set Y) :
  0 <= loss -> finite_set J0 -> J0 `<=` I -> disjoint J0 -> covers J0 ->
  (forall y, J0 y -> ready y) ->
  (wt rho I <= ((exp 1)^+2*loss*100^+m)%:E * wt (coord tau) O)%E.
Proof.
move=> ln fs sub sep cover local.
have [mn [rn [mm [rm var]]]] := tv.
have mr := aer_total_measure var.
have br Z := @borel_regular_borel_measurable R Y rho mr
  (radon_borel_regular mr (aer_total_radon var)) Z.
have [mt bt] := aer_selection_energy tube geo.
have mc := measure_pushforward_is_measure (phi : X -> Y)
  (measure_restrict_is_measure mt (psi @` Q)).
have bc Z := @aer_coordinate_borel R n m S W A Q phi psi chart cq qa tau bt Z.
exact (aer_gaussian_sum sp mr mc br bc ln fs sub sep cover
  (fun y hy => aer_gaussian_chart_ball (sub _ hy) (local _ hy))).
Qed.
End GaussianChart.
