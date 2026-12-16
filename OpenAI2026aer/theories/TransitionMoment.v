(** OpenAI (2026), Lemma 2.9. The contribution from differentiating
    the cut-off has a bound uniform in the radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport StieltjesDistributionFunction SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps PushforwardMeasurableSets
  RealCurveDerivativeUP BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic
  RadonBorelRegularity HausdorffClosedCoverAgreement.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps AllardLocalWeightRegularity.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace
  HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal
  OperatorCalculus ChartCoordinates CoordinateGradient FieldLocalisation ShapeTrace
  VariationContinuity ParametricField TangentTensor TubeTilt MassExcess TotalVariation
  MassVariation GaussianCoordinates BundleCut ChartLocal ParametricDivergence
  GaussianProbes SignedTestError SignedChartAction NearestTube NearestDifferential
  TangentRegularity LiftField LiftNormal TensorDerivative MeanField RelativeDerivative
  LiftCurvature ShapeInverse LiftEstimate LiftPointwise CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian BorelJacobian ScaledVariation BundleIntegrals
  VariationTerms LiftStationarity VariationError FlatTube CurvedVariation
  RadialContinuity SelectionChart GaussianDivergence GaussianGeometricError
  PatchLiftContinuity ChartPullback CompactPatchTest RealIntegrals IntegralCauchy
  GaussianBundle GaussianBundleBounds GaussianIntegralBounds ProjectedBorel
  ChartVariation GaussianBalance GaussianStationarity GaussianAction GaussianMeasures
  GaussianIdentity GaussianTransition GaussianTail.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section TransitionMoment.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Variables (k : R) (U : set X) (tube : @aer_nearest_tube R n m S U k).
Local Notation surface := (aer_tube_manifold tube).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation into := (fun z : L => @aer_tube_range R n m S U k tube (pos z) (set_valP z)).
Variables (Xi : V -> Hom V H) (D0 : V -> H) (curved : bool)
  (V0 : set L -> \bar R) (P0 : V -> H).
Hypothesis setting : aer_selection_tube k S Xi D0 curved V0 P0.
Local Notation weight := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward p weight).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation en := (fun z => tilt z + ref z).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation pull a := (fun z : L => back a (base z)).

Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Variables (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ha : is_measure (coord Ha)) (hr : is_radon_measure (coord Ha)).
Variable q : nat.
Local Notation signed := (aer_mass_action na nr ha hr q%:R).
Variable rho : set Y -> \bar R.
Hypothesis tv : aer_total_variation signed rho.
Local Notation R0 := (radon_compact_integral (aer_total_measure tv) (aer_total_radon tv)).
Local Notation j := ((l^+m)^-1).

Variables (x : Y) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (hn : 0 <= h) (cut : aer_chart_cutoff x K h f eta df).
Local Notation edge := (fun z : L => pull eta z * en z).
Local Notation tail r := (aer_gaussian_weight x r eta).
Local Notation moment r := (fun z : L => pull (tail r) z * en z).
Local Notation bound r := (@aer_gaussian_tail R m h r).
Local Notation J0 := (@aer_gaussian_transition_constant R n).

(** Source for [aer_transition_bundle]: blueprint eq:lt:chart-tail.
    The integral on the right is independent of the radius.
    The zero extension contributes nothing off the patch. *)
Lemma aer_transition_bundle (s a v : R) :
  0 < s -> int edge a -> int (moment s) v -> v <= bound s * a.
Proof.
move=> sp ia iv.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
apply: (real_total_integral_le integral.1.1 iv
  (real_total_integral_scale integral.1.1 (bound s) ia))=> z.
rewrite /= [leRHS]mulrA.
apply: (ler_wpM2r (addr_ge0 (aer_tube_tilt_nonnegative tube z)
  (@aer_tube_weight_nonnegative R n m S U Xi D0 curved z))).
case: (pselect (patch (base z)))=> pz.
- rewrite !(aer_chart_lift_on _ _ pz).
  exact (aer_gaussian_transition_weight sp hn cut _).
by rewrite !(aer_chart_lift_off _ _ pz) mulr0.
Qed.

(** Source for [aer_transition_variation]: blueprint eq:lt:chart-tail,
    applied to the variation of the signed mass. *)
Lemma aer_transition_variation (s : R) :
  0 < s -> R0 (tail s) <= bound s * R0 eta.
Proof.
move=> sp.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have ct := aer_cutoff_envelope cut.
have ce := aer_patch_test ck ct eo.
have ke := aer_gaussian_weight_test x ck ct eo sp.
pose mm := aer_total_measure tv; pose rm := aer_total_radon tv.
apply: (real_total_integral_le mm (radon_compact_integral_laws mm rm ke)
  (real_total_integral_scale mm (bound s) (radon_compact_integral_laws mm rm ce))).
exact (aer_gaussian_transition_weight sp hn cut).
Qed.
(** Source for [aer_transition_moment]: blueprint eq:lt:chart-tail
    and eq:lt:gaussian-curved. The same integral of the majorant
    of the cut-off derivative works for every radius. *)
Theorem aer_transition_moment :
  exists a : R, [ /\ int edge a, 0 <= a, 0 <= R0 eta &
    forall (s v b : R), 0 < s -> int (moment s) v ->
      `|b| <= s^+2 * J0 * (j*(v+R0 (tail s))) ->
      `|b| <= s^+2 * J0 * bound s * (j*(a+R0 eta)) ].
Proof.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have ct := aer_cutoff_envelope cut.
have ce := aer_patch_test ck ct eo.
have [a ia] := aer_patch_bundle_error geo tube setting ct eo.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
have mm := integral.1.1.
exists a; split=> //.
- apply: (aer_real_integral_nonnegative mm ia).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> z _.
  apply: mulr_ge0; last exact (addr_ge0 (aer_tube_tilt_nonnegative tube z)
    (@aer_tube_weight_nonnegative R n m S U Xi D0 curved z)).
  case: (pselect (patch (base z)))=> pz.
  + by rewrite (aer_chart_lift_on _ _ pz); apply: aer_cutoff_positive cut _.
  by rewrite (aer_chart_lift_off _ _ pz).
- pose mr := aer_total_measure tv.
  apply: (aer_real_integral_nonnegative mr
    (radon_compact_integral_laws mr (aer_total_radon tv) ce)).
  apply: (measure_almost_everywhere_mono mr _ (measure_almost_everywhere_true mr))=> y _.
  exact (aer_cutoff_positive cut y).
move=> s v b sp iv le.
have lp := aer_gaussian_scale geo.
have jn : 0 <= j by rewrite invr_ge0 exprn_ge0 ?ltW.
have cn : 0 <= J0 := addr_ge0 (mulr_ge0 (ler0n R 4) (ler0n R n)) (ler0n R 12).
have high := lerD (@aer_transition_bundle s a v sp ia iv) (@aer_transition_variation s sp).
rewrite -mulrDr in high.
apply: (le_trans le).
apply: (le_trans (ler_wpM2l (mulr_ge0 (sqr_ge0 s) cn) (ler_wpM2l jn high))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End TransitionMoment.
