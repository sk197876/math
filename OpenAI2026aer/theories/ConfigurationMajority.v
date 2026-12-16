(** OpenAI (2026), Lemma 2.7. The majority assertion for
    the selected multiplicity of the nearest point projection. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationMajority.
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
Variables (k A0 L0 M1 C0 B0 delta : R) (j q : nat).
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
Local Notation A1 := (R_n R j).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation listQ := ('I_q -> A1)%type.

(** Source for [aer_lemma_2_7_majority]: blueprint lt:config,
    majority assertion. The coordinates and radius are in
    physical units. The scalar selection is that of Lemma 2.5
    with error coefficient B0. The normalised mass bound refers
    to the outer ball. *)
Theorem aer_lemma_2_7_majority :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 -> 0 <= M1 ->
  0 <= C0 -> 0 <= B0 -> 0 < delta ->
  exists K0 t : R, [ /\ 0 < K0, 0 < t &
    forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
      (Xi : E -> J) (D : E -> H) (curved : bool)
      (V : set (bundle U) -> \bar R) (P : E -> H)
      (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E)
      (C : E -> Hom E T) (M0 : T -> Hom T E) (Q : set Y) (s d : R)
      (W1 : set X) (Z0 : E -> Hom E A1) (DZ : E -> Hom E (Hom E A1)),
    @is_euclidean_submanifold R n m 3 S ->
    @aer_reference_tensor R n m S Xi ->
    @aer_tangential_derivative R n m S (aer_mean_field Xi) D ->
    (curved = false -> forall y, S y -> forall u v, Xi y u v = 0) ->
    @aer_tensor_derivative_bound R n S k Xi ->
    is_local_integral_varifold V ->
    @allard_local_total_first_variation R n m U V U = 0%E ->
    @aer_proper_on_support R n m U V (point S) S ->
    is_norm_class_one_field N N U (point S) P ->
    is_norm_coordinate_system GN GT S W A phi psi 2%N ->
    norm_class GT GO A M0 1%N ->
    (forall y, W y -> has_norm_differential N NT W phi y (C y)) ->
    (forall x, A x -> has_norm_differential NT N A psi x (M0 x)) ->
    compact Q -> Q `<=` A -> outer `<=` Q -> open W ->
    0 < s -> s <= L0 -> aer_scalar_chart_bounds A M0 (R0 s) s L0 ->
    (forall x, outer x -> A0^-1 <= R0 s * Jac (M0 x) <= A0) ->
    0 <= d -> d <= t ->
    let F := (fun z : bundle U => point S (pt (set_val z))) in
    let proj := (fun w : bundle U -> R =>
      measure_pushforward F (measure_with_density V (real_total_integrand w))) in
    let Z := psi @` outer in
    ((R0 s)%:E * (proj (aer_tube_tilt tube) Z +
      proj (@aer_tube_weight R n m S U Xi D curved) Z) <= d%:E)%E ->
    let loc := (fun r : set X -> \bar R =>
      measure_scale (R0 s) (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q)))) in
    let nu := loc (measure_pushforward (point S) (@local_varifold_weight R n m U V)) in
    let mu := loc Ha in
    let base := measure_pushforward (point S) (@local_varifold_weight R n m U V) in
    ((R0 s)%:E * base Z <= M1%:E)%E ->
    S `<=` W1 -> is_norm_class_one_field N ON W1 Z0 DZ ->
    aer_frame_estimates S Z0 DZ Z C0 curved ->
    forall (mp : is_measure nu) (rp : is_radon_measure nu)
      (mr : is_measure mu) (rr : is_radon_measure mu) (r w J0 : R),
    aer_ball_selection (fun x => R0 s * Jac (M0 x)) mp rp mr rr
      (fun x => @aer_density_count R n m U V (point S) P (psi x)) A0 r d B0 J0 w q ->
    let g := aer_height_coordinates S Z0 in
    exists (u : listQ) (y : X), [ /\ (psi @` ball) y,
      aer_matching_fibre V (point S) P g u 0 y &
      aer_majority_configuration V (point S) P g Ha (psi @` ball) u
        (K0*s*Num.sqrt d) delta ] ].
Proof.
move=> /andP [md mn] kn ap lp mp cn bn dp.
have hn := addr_ge0 (mulr_ge0 (ler0n R 2) cn) ler01.
have [K0 [t [kp tp pick]]] :=
  aer_configuration_constants j q md kn ap (ltW lp) mp hn bn dp.
exists K0,t; split=> //.
move=> S U tube Xi D curved V P W A phi psi C M0 Q s d W1 Z0 DZ
  high tensor der flat curv integral stationary proper smooth chart cm dc dm
  cq qa oq ow sp sl bounds density dn small F proj Z defect loc nu mu base
  mass sw dz frame mv rv mm rm r w J0 sel g.
have cp : 0 < R0 s by rewrite invr_gt0 exprn_gt0.
have [b [_ bd eq]] := aer_scalar_radius_mass sp dn defect.
have high0 : ((R0 s)%:E * (base Z + 0) <= M1%:E)%E by rewrite adde0.
have [B1 [_ b1 eq1]] := aer_scalar_radius_mass sp mp high0.
rewrite adde0 in b1.
have eb : R0 s * b <= d by rewrite eq.
have mb : R0 s * B1 <= M1 by rewrite eq1.
have [xs entries] := aer_density_entries V (point S) P q.
pose list := fun y i => g (xs y i).
have lists : aer_fibre_positions S V P psi (fun x => xs (psi x)).
  by move=> x [_ hit]; exact (entries _ hit).
have raw := aer_configuration_frame high mn tensor der flat integral proper smooth chart
  cm dc dm cq qa oq cp ap density ow stationary curv sp sl bounds b1 bd mp dn mb eb
  lists sw dz cn frame pick small sel.
destruct raw as [v [x [vol0 bx hit low]]].
exists (list (psi x)), (psi x); split.
- by exists x.
- split=> //; exists (xs (psi x)); split; first exact (entries _ hit).
  exact (aer_matches_refl _).
have bp : ball `<=` Q by move=> y uy; apply: (@oq y); apply: (lt_trans uy); rewrite ltr1n.
apply: (aer_configuration_volume chart qa bp sp vol0).
apply: (le_trans _ low); apply: (measure_mono mm)=> y [by' bad].
split; first exact by'.
move=> [good close]; apply: bad; split=> //.
by exists (xs (psi y)); split; first exact (entries _ good).
Qed.
End ConfigurationMajority.
