(** OpenAI (2026), Corollary 2.8. The original list on a
    larger patch. See blueprint eq:lt:polynomial-dilation. *)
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
  DilationLists ListContinuity IntegralCauchy FixedChartConfiguration.
From Federer Require Import MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationTransport.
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
Variables (r d C M1 : R) (u v : listQ) (Cp Cb : R -> R).
Hypotheses (rp : 0 < r) (range0 : 0 <= d <= 1) (cp : 0 < C)
  (near : aer_matches u v (4*(C*r*Num.sqrt d)))
  (high : sup0 d r v Cb).
Local Notation newB := (fun z => Cb z+4*C).
Local Notation newP := (fun z => aer_dilation_moment_constant (Cp z) C M1 z).

(** Source for [aer_dilation_support]: blueprint eq:lt:config-sup
    and eq:lt:polynomial-dilation. Apply the comparison on the
    whole relative support in the larger patch. *)
Theorem aer_dilation_support : sup0 d r u newB.
Proof.
move=> beta bp bh bm x sx ix.
exact (aer_dilation_sup_shift rp cp range0 bp bh
  (aer_list_distance_match qp (g x) (aer_matches_sym near))
  (@high beta bp bh bm x sx ix)).
Qed.

Hypotheses (mp : (0 < m)%N) (mn : 0 <= M1)
  (var : allard_local_varifold V) (ou : open U)
  (mass : (nu (patch r) <= (M1*r^+m)%:E)%E)
  (bi : borel_set (patch r : set X))
  (cont : forall x, U x -> {for x, continuous p})
  (cg : forall x, U x -> {for x, continuous (g : X -> Z)}).
Local Notation I := (supp `&` region r).
Local Notation mu := (measure_restrict weight (region r)).

(** Source for [aer_dilation_integrable]: blueprint eq:lt:config-moment.
    Use the bound on the support for one admissible exponent
    to obtain existence of the moment about the original list. *)
Lemma aer_dilation_integrable (z : R) :
  2 < z -> m%:R*(1/2-1/z) < 1 ->
  exists w : R, is_measure_integral mu (real_total_integrand
    (fun x : X => pow (dist u x) z)) w%:E.
Proof.
move=> z2 limit.
have [bp bh bm _] := aer_configuration_exponent_range mp z2 limit.
have zp := lt_trans (ltr0n R 2) z2.
have bound x (ix : I x) := @aer_dilation_support _ bp bh bm x ix.1 ix.2.
have mw := allard_local_weight_is_measure var.
have br := allard_local_weight_borel_regular ou var.
have eq : 2*r/2 = r by rewrite [2*r]mulrC mulfK.
have borel : borel_set I.
  rewrite -eq.
  apply: (aer_inner_borel V ou _ cont).
  by rewrite eq.
have id : mu = measure_restrict weight I.
  by rewrite -eq; exact (aer_inner_restriction p psi a (2*r) var).
have fin : (weight I < +oo)%E.
  apply: (le_lt_trans _ (le_lt_trans mass (ltry _))).
  by apply: (measure_mono mw); exact: subIsetr.
have gc x (ix : I x) := @cg x ix.1.1.
rewrite id.
exact (aer_list_moment_exists mw br borel fin gc zp bound).
Qed.
(** Source for [aer_dilation_moments]: blueprint eq:lt:config-moment
    and eq:lt:polynomial-dilation. The coefficient uses the
    normalised mass bound on the same patch. *)
Theorem aer_dilation_moments : moment d r v Cp -> moment d r u newP.
Proof.
move=> local z z2 limit.
have [b [ib bn hi]] := @local _ z2 limit.
have [a0 ia] := aer_dilation_integrable z2 limit.
have mw := allard_local_weight_is_measure var.
have mm := measure_restrict_is_measure mw (region r).
have an : 0 <= a0.
  apply: (aer_real_integral_nonnegative mm ia).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  exact (real_power_nonnegative (dist u x) z).
have size0 : (mu setT <= (M1*r^+m)%:E)%E by rewrite /measure_restrict setIT.
have zp := lt_trans (ltr0n R 2) z2.
have cn := mulr_ge0 (ler0n R 4) (mulr_ge0 (ltW (mulr_gt0 cp rp)) (sqrtr_ge0 d)).
have bound := aer_list_moment_comparison mm zp cn near size0 ia ib.
exists a0; split=> //.
exact (aer_dilation_root rp (exprn_gt0 m rp) an bn cp mn zp hi bound).
Qed.
End DilationTransport.
