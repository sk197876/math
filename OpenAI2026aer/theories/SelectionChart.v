(** OpenAI (2026), Lemmas 2.5 and 2.7. State the chart
    assumptions at an arbitrary centre and physical radius. *)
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
  ScalarPropagation NormalList DescentPatch DescentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionChart.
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

(** Source for [aer_chart_maps]: blueprint st:scaling,
    eq:st:scaled-volume. The local parametrisation incorporates
    both the translation and the change of scale. *)
Record aer_chart_maps := {
  aer_chart_neighbourhood : set X;
  aer_chart_parameters : set Y;
  aer_chart_inverse : E -> T;
  aer_chart_map : T -> E;
  aer_chart_inverse_derivative : E -> Hom E T;
  aer_chart_derivative : T -> Hom T E;
  aer_chart_compact : set Y
}.

(** Source for [aer_selection_chart]: blueprint lt:config
    and lt:scalar. Only the two indicated images of a
    normalised chart are needed to identify the balls. *)
Definition aer_selection_chart (S I Z : set X) (s : R) (c : aer_chart_maps) :=
  let W := aer_chart_neighbourhood c in
  let A := aer_chart_parameters c in
  let phi := aer_chart_inverse c in
  let psi := aer_chart_map c in
  let C := aer_chart_inverse_derivative c in
  let M0 := aer_chart_derivative c in
  let Q := aer_chart_compact c in
  is_norm_coordinate_system GN GT S W A phi psi 2%N /\
  norm_class GT GO A M0 1%N /\
  (forall y, W y -> has_norm_differential N NT W phi y (C y)) /\
  (forall x, A x -> has_norm_differential NT N A psi x (M0 x)) /\
  compact Q /\ Q `<=` A /\ outer `<=` Q /\ open W /\
  0 < s /\ s <= L0 /\ aer_scalar_chart_bounds A M0 (R0 s) s L0 /\
  (forall x, outer x -> A0^-1 <= R0 s * Jac (M0 x) <= A0) /\
  I = psi @` ball /\ Z = psi @` outer.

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

(** Source for [aer_selection_tube]: blueprint st:setting,
    st:measures and lt:scalar. These hypotheses do not vary
    in the descent. *)
Definition aer_selection_tube :=
  @is_euclidean_submanifold R n m 3 S /\
  @aer_reference_tensor R n m S Xi /\
  @aer_tangential_derivative R n m S (aer_mean_field Xi) D /\
  (curved = false -> forall y, S y -> forall u v, Xi y u v = 0) /\
  @aer_tensor_derivative_bound R n S k Xi /\
  is_local_integral_varifold V /\
  @allard_local_total_first_variation R n m U V U = 0%E /\
  @aer_proper_on_support R n m U V p S /\
  is_norm_class_one_field N N U p P.

(** Source for [aer_selected_patch]: blueprint lt:scalar,
    eq:lt:scalar-mass. Keep the actual selection on the
    normalised ball of radius two. *)
Definition aer_selected_patch (c : aer_chart_maps) (s d B0 : R) (q : nat) :=
  let phi := aer_chart_inverse c in
  let psi := aer_chart_map c in
  let M0 := aer_chart_derivative c in
  let Q := aer_chart_compact c in
  let loc := (fun r : set X -> \bar R =>
    measure_scale (R0 s) (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q)))) in
  exists (mp : is_measure (loc nu)) (rp : is_radon_measure (loc nu))
    (mr : is_measure (loc Ha)) (rr : is_radon_measure (loc Ha)) (w : R),
    aer_ball_selection (fun x => R0 s * Jac (M0 x)) mp rp mr rr
      (fun x => count (psi x)) A0 (1/4) d B0 K w q.

Variables (j : nat) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).

(** Source for [aer_selection_frame]: blueprint st:scaling,
    eq:st:gauge and eq:st:chart-bound. Restrict the estimates
    on the normal frame to the enlarged ball. *)
Definition aer_selection_frame (Z : set X) :=
  S `<=` W1 /\ is_norm_class_one_field N ON W1 Z0 DZ /\
  aer_frame_estimates S Z0 DZ Z C0 curved.

(** Source for [aer_selection_frame_subset]: blueprint lt:config.
    Retain the same frame on every smaller patch. *)
Lemma aer_selection_frame_subset (Z Z' : set X) :
  Z' `<=` Z -> aer_selection_frame Z -> aer_selection_frame Z'.
Proof.
move=> sub [sw [dz [normal cont diff]]].
split=> //; split=> //; constructor=> y hy.
- exact (normal y (sub _ hy)).
- exact (cont y (sub _ hy)).
exact (diff y (sub _ hy)).
Qed.
End SelectionChart.
