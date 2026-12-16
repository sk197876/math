(** OpenAI (2026), Lemma 2.7. Measures and continuity
    for the descent on the reference surface. *)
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
From OpenAI2026aer Require Import SelectionStep BorelJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionMeasure.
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
Hypothesis geo : aer_selection_tube k S Xi D curved V P.

(** Source for [aer_selection_energy]: blueprint st:measures,
    eq:st:measures. The sum of the two projected measures
    measures each Borel patch. *)
Lemma aer_selection_energy :
  is_measure tau /\ forall A, borel_set A -> measure_measurable tau A.
Proof.
have [_ [_ [_ [_ [_ [integral [_ [_ smooth]]]]]]]] := geo.
have var := integral.1.
have cf : continuous F := aer_projected_continuous smooth.
have en := aer_tube_tilt_nonnegative tube.
have ln := @aer_tube_weight_nonnegative R n m S U Xi D curved.
split.
- exact (measure_binary_addition_is_measure (aer_weighted_image_measure var.1 F en)
    (aer_weighted_image_measure var.1 F ln)).
move=> A ba.
exact (measure_binary_addition_measurable (aer_weighted_image_borel var.1 var.2 cf en ba)
  (aer_weighted_image_borel var.1 var.2 cf ln ba)).
Qed.

Variables (j : nat) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).

(** Source for [aer_selection_coordinates]: blueprint st:scaling
    and eq:lt:config-moment. Both the projection and the
    moving height coordinates are continuous on the tube. *)
Lemma aer_selection_coordinates (Z : set X) :
  aer_selection_frame S curved W1 Z0 DZ C0 Z ->
  (forall x, U x -> {for x, continuous p}) /\
  (forall x, U x -> {for x, continuous (g : X -> inner_metric_space (@euclidean_inner_productP R j))}).
Proof.
move=> [sw [dz frame]].
have [_ [_ [_ [_ [_ [_ [_ [_ smooth]]]]]]]] := geo.
split; first exact (fun x ux => aer_class_one_continuous_at smooth ux).
have [Y0 [dy _]] := aer_height_coordinates_field tube sw dz smooth.
move=> x ux Z' hz.
have zn := (@inner_real_norm_same_nbhs R _ _ (@euclidean_inner_productP R j) (g x) Z').1 hz.
have pre := @norm_class_zero_continuous_at R E (R_n R j) N _
  GN (inner_norm_real_norm (@euclidean_inner_productP R j))
  U g x (norm_class_one_zero dy) ux Z' zn.
exact ((@inner_real_norm_same_nbhs R E _ hB x (g @^-1` Z')).2 pre).
Qed.

Variables (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E) (Q : set Y).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).

(** Source for [aer_selection_image]: blueprint eq:st:scaled-volume,
    eq:lt:config-moment. Every Borel part of the compact chart
    has Borel image. The chart is injective there. *)
Theorem aer_selection_image :
  (forall x y, Q x -> Q y -> psi x = psi y -> x = y) /\
  forall G : set Y, G `<=` Q -> borel_set G -> @borel_set X (psi @` G).
Proof.
split.
- move=> x y qx qy eq.
  by rewrite -(norm_coordinate_cancel chart (@qa _ qx)) eq (norm_coordinate_cancel chart (@qa _ qy)).
move=> G sub bg.
have [p0 [c agree]] := aer_compact_coordinates chart cq qa.
have eq : psi @` G = (psi @` Q) `&` (p0 @^-1` G).
  apply/seteqP; split.
  - move=> _ [x ux <-].
    have px := sub _ ux.
    have dy : (psi @` Q) (psi x) by exists x.
    by split=> //; rewrite /preimage /= (agree _ dy) (norm_coordinate_cancel chart (@qa _ px)).
  move=> y [dy uy].
  rewrite /preimage /= (agree _ dy) in uy.
  move: dy uy=> [x px <-]; rewrite (norm_coordinate_cancel chart (@qa _ px)).
  by move=> ux; exists x.
rewrite eq.
have cd := aer_chart_compact_image chart cq qa.
exact (borel_family_binary_intersection (borel_sets_family X)
  (closed_borel_set (compact_closed (@metric_hausdorff R X) cd))
  (borel_function_preimage (continuous_borel_function c) bg)).
Qed.
End SelectionMeasure.
