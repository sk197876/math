(** OpenAI (2026), Corollary 2.8. The support estimate
    multiplied by the Gaussian in the parameter space. *)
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
  DilationTransport DilationMass DilationSelection DilationOverlap DilationBranch.
From Federer Require Import MetricClosedBalls.

From OpenAI2026aer Require Import GaussianKernel GaussianGrowth PolynomialMoment
  PolynomialDilations ProjectedBorel CoordinateBorel GaussianMoments
  GaussianMomentBound GaussianPointwise GaussianAnnulus.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianSupport.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).

(** Source for [aer_support_coefficient]: blueprint eq:lt:polynomial-dilation.
    Use the same polynomial loss for all admissible beta. *)
Definition aer_support_coefficient (J : R) :=
  xget 0 [set K : R | 0 < K /\
    forall q A y T : R, 0 <= A -> 1 <= T -> q < T ->
    (forall t, 1 <= t <= T -> q < t -> y <= A*pow t (1+J)) ->
    E (-(q^+2/2))*y <= K*A].

(** Source for [aer_support_coefficient_bound]: blueprint
    eq:lt:polynomial-dilation. *)
Lemma aer_support_coefficient_bound (J : R) :
  0 <= J -> 0 < aer_support_coefficient J /\
    forall q A y T : R, 0 <= A -> 1 <= T -> q < T ->
    (forall t, 1 <= t <= T -> q < t -> y <= A*pow t (1+J)) ->
    E (-(q^+2/2))*y <= aer_support_coefficient J*A.
Proof.
move=> jn.
have jp : 0 < 1+J by rewrite ltr_wpDr.
exact (@xgetPex _ 0 _ (aer_gaussian_pointwise jp)).
Qed.
End GaussianSupport.
Section GaussianSupportEstimate.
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
Variables (W : set X) (A : set Y) (phi : E -> T).
Variables (u : listQ) (D0 J0 d s t0 : R) (Cb : R -> R).
Local Notation err := (aer_dilation_error D0 J0 d).
Local Notation E0 := (@RealExponential.exponential R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Zg := (pow (2*pi) (-(m%:R/2))).
Local Notation G := (aer_gaussian a s m).
Local Notation disk t := (ob a (t*s)).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (inc : disk t0 `<=` A)
  (Dn : 0 <= D0) (jn : 0 <= J0) (dn : 0 <= d) (sp : 0 < s) (one : 1 <= t0)
  (high : forall t, 1 <= t <= t0 -> sup0 (err t) (t*s) u Cb).

(** Source for [aer_gaussian_support]: blueprint eq:lt:config-sup
    and eq:lt:polynomial-dilation. The coefficient is independent
    of the point in the relative support and the last radius. *)
Theorem aer_gaussian_support :
  let K1 := Zg*aer_support_coefficient J0 in
  0 < K1 /\
  forall beta : R, 0 < beta -> beta < 1/2 -> m%:R*beta < 1 ->
  forall x, supp x -> region (t0*s) x ->
    s^+m * G (phi (p x)) * dist u x <=
    K1 * (`|Cb beta|*s*pow (D0*d) beta).
Proof.
move=> K1.
have [kp bound] := aer_support_coefficient_bound jn.
have zp := aer_gaussian_factor_positive R m.
split; first exact (mulr_gt0 zp kp).
move=> beta bp bh bm x sx ix.
have [y hy ey] := ix.
have eq : phi (p x) = y by rewrite -ey (norm_coordinate_cancel chart (@inc y hy)).
pose h := mdist a y / s.
have in0 : h < t0 by rewrite /h ltr_pdivrMr.
pose b := `|Cb beta|*s*pow (D0*d) beta.
have bn := mulr_ge0 (mulr_ge0 (normr_ge0 (Cb beta)) (ltW sp))
  (real_power_nonnegative (D0*d) beta).
have local t (ht : 1 <= t <= t0) (le : h < t) : dist u x <= b*pow t (1+J0).
  have sub : region (t*s) x.
    exists y=> //; by move: le; rewrite /h ltr_pdivrMr.
  apply: (le_trans (@high t ht beta bp bh bm x sx sub)).
  have b1 : beta <= 1 by apply: (le_trans (ltW bh)); rewrite ler_pdivrMr // mul1r ler1n.
  exact (aer_polynomial_width Dn jn dn sp (Cb beta) (andP ht).1 bp b1).
have hi := @bound h b (dist u x) t0 bn one in0 local.
rewrite eq /G /aer_gaussian.
have pos := exprn_gt0 m sp.
rewrite !mulrA [s^+m*Zg]mulrC -(mulrA Zg (s^+m)) (mulfV (lt0r_neq0 pos)) mulr1.
have ans := ler_wpM2l (ltW zp) hi.
by rewrite /K1 /b /h !mulrA in ans *.
Qed.
End GaussianSupportEstimate.
