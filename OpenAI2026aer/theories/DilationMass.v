(** OpenAI (2026), Corollary 2.8. The uniform mass bound
    needed to compare moments on admissible dilations. *)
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

Section DilationMass.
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
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z))
  (ow : open W) (ap : 0 < A0).
Variables (B0 t0 : R).
Hypotheses (bn : 0 <= B0) (law : aer_patch_count_law n m k A0 L0 B0 t0).

(** Source for [aer_dilation_mass_constant]: blueprint
    eq:lt:polynomial-dilation. The count is selected on
    the eightfold enlargement. *)
Definition aer_dilation_mass_constant := m0 B0 * 8^+m.

(** Source for [aer_dilation_mass_nonnegative]: blueprint
    eq:lt:polynomial-dilation. *)
Lemma aer_dilation_mass_nonnegative : 0 <= aer_dilation_mass_constant.
Proof.
have an := ltW ap.
have on := ltW (euclidean_unit_ball_volumeE R m).2.
have r2 := exprn_ge0 m (ler0n R 2).
apply: (mulr_ge0 _ (exprn_ge0 m (ler0n R 8))).
apply: addr_ge0; first exact (mulr_ge0 (ler0n R q) (mulr_ge0 an on)).
apply: addr_ge0; first exact (mulr_ge0 r2 (addr_ge0 ler01 (mulr_ge0 r2 (sqr_ge0 k)))).
exact (mulr_ge0 an (mulr_ge0 (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) (ler0n R q))) bn)).
Qed.

(** Source for [aer_dilation_mass]: blueprint eq:lt:polynomial-dilation.
    Apply Lemma 2.5 at eight times the radius. Identify the
    selected integer and then restrict to the given patch. *)
Theorem aer_dilation_mass (r d : R) :
  0 < r -> 0 <= d -> d <= t0 -> d <= 1 ->
  top r `<=` A -> aer_base_metric_bounds A M0 (top r) (8*r) A0 L0 -> 8*r <= L0 ->
  (exists e B1, aer_selected_patch k A0 S V P (ch (8*r)) (8*r) e B1 q) ->
  (tau (patch (32*r)) <= (d*r^+m)%:E)%E ->
  (nu (patch r) <= (aer_dilation_mass_constant*r^+m)%:E)%E.
Proof.
move=> rp dn dt d1 za bounds sl [e [B1 first]] defect.
have eq : 4*(8*r) = 32*r by rewrite mulrA -natrM.
have pos := mulr_gt0 (ltr0n R 8) rp.
have sub : cb a (4*(8*r)) `<=` top r by rewrite eq.
have sys := aer_dilation_selection_chart pos chart cm dc dm ow za bounds (lexx _) sl sub.
rewrite eq in sys.
have le : r <= 8*r by apply: (ler_peMl (ltW rp)); rewrite ler1n.
have price := ler_wpM2l dn (lerXn2r m (ltW rp) (ltW pos) le).
have high : (tau (patch (32*r)) <= (d*(8*r)^+m)%:E)%E.
  by apply: (le_trans defect); rewrite lee_fin.
have hp := exprn_gt0 m pos.
have ip : (0 <= (R0 (8*r))%:E)%E by rewrite lee_fin invr_ge0 ltW.
have en : ((R0 (8*r))%:E * tau (patch (32*r)) <= d%:E)%E.
  apply: (le_trans (lee_wpmul2l ip high)).
  by rewrite -EFinM mulrCA mulVf ?gt_eqF // mulr1.
have [q' picked] := @law S U tube Xi D curved V P _ _ (8*r) d _ geo sys dn dt en.
have same := aer_patch_selection_unique first picked.
subst q'.
have hi := aer_patch_mass_bound sys ap qp bn d1 picked.
rewrite exprMn (mulrA (m0 B0) (8^+m) (r^+m)) in hi.
have inc : patch r `<=` patch (8*r).
  by move=> _ [x hx <-]; exists x=> //; exact (lt_le_trans hx le).
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have mn := measure_pushforward_is_measure p (allard_local_weight_is_measure integral.1).
exact (le_trans (measure_mono mn inc) hi).
Qed.
(** Source for [aer_dilation_volume]: blueprint eq:lt:polynomial-dilation.
    Use the original radius in the volume bounds for comparing
    the two majority sets. *)
Lemma aer_dilation_volume (r : R) :
  0 < r -> top r `<=` A ->
  aer_base_metric_bounds A M0 (top r) (8*r) A0 L0 -> 8*r <= L0 ->
  ((low*r^+m)%:E <= Ha (patch r) <= (upper*r^+m)%:E)%E /\
  borel_set (patch r : set X).
Proof.
move=> rp za bounds sl.
have le : r <= 8*r by apply: (ler_peMl (ltW rp)); rewrite ler1n.
have sub : cb a (4*r) `<=` top r.
  by move=> y hy; apply: (le_trans hy); rewrite ler_pM2r // ler_nat.
have sys := aer_dilation_selection_chart rp chart cm dc dm ow za bounds le sl sub.
split; first exact (aer_patch_volume_bounds sys ap).
have cq := @euclidean_closed_metric_ball_compact R m a (32*r).
apply: (aer_selection_image chart cq za).2; last exact (open_borel_set (metric_open_ball_open a r)).
move=> y hy; apply: sub.
apply: (le_trans (ltW hy)); by apply: (ler_peMl (ltW rp)); rewrite ler1n.
Qed.
End DilationMass.
