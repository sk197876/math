(** OpenAI (2026), Lemma 2.9. The three measures contributing
    to the error are the signed variation, tilt and reference weight. *)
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
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps.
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
  PatchLiftContinuity ChartPullback CompactPatchTest.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

From OpenAI2026aer Require Import RealIntegrals IntegralCauchy GaussianBundle GaussianBundleBounds
  GaussianIntegralBounds.

From Federer Require Import PushforwardMeasurableSets RealCurveDerivativeUP
  BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic RadonBorelRegularity
  HausdorffClosedCoverAgreement CompactSupportFunctionUP.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import ProjectedBorel ChartVariation.
From OpenAI2026aer Require Import GaussianBalance GaussianStationarity GaussianAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianMeasures.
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

(** Source for [aer_gaussian_measurable_patch]: blueprint
    eq:st:scaled-daniell. Both measures can be restricted to the
    compact image of K before changing variables. *)
Lemma aer_gaussian_measurable_patch :
  [ /\ is_measure nu, is_measure Ha, measure_measurable nu patch &
    measure_measurable Ha patch ].
Proof.
have [_ [_ [_ [_ [_ [integral [_ [_ dp]]]]]]]] := setting.
have var := integral.1.
have hm := @hausdorff_measure_is_measure R X m.
have cp := (aer_gaussian_patch geo).1.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
split=> //.
- exact (measure_pushforward_is_measure p (allard_local_weight_is_measure var)).
- apply: pushforward_measurable_from_preimage.
  exact (@aer_projected_borel_preimage R n m U V0 p var (aer_tube_open tube)
    (fun z hz => @aer_class_one_continuous_at R n U p P0 dp z hz) patch bp).
exact (borel_regular_borel_measurable hm (@hausdorff_measure_borel_regular R X m) bp).
Qed.

Variables (x : Y) (s : R) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W0 := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation radial :=
  (fun z : L => aer_radial_defect (plane z) (E (phi (base z)) (u (phi (base z))))).
Local Notation bulk := (fun z : L => pull W0 z * en z).
Local Notation edge := (fun z : L => pull tail z * en z).
Local Notation stress := (fun z : L => pull gg z * (tilt z - radial z)).
Hypotheses (mn : (m <= n)%N) (t : R) (tn : 0 <= t)
  (small : forall q0, U q0 -> measure_support weight q0 ->
    patch (p q0) -> N (q0-p q0) <= t).
Local Notation factor := (@aer_gaussian_geometric_factor R m k t d l).
Local Notation alpha := ((if curved then factor else 0)+6*d).
Local Notation beta := (n%:R*(6*d)).
Local Notation H0 := (beta+alpha).
Local Notation J0 := (@aer_gaussian_transition_constant R n).

(** Source for [aer_gaussian_variation_moments]: blueprint
    eq:lt:gaussian-curved. The two positive test functions are
    integrated against the variation of the signed mass. *)
Lemma aer_gaussian_variation_moments :
  0 <= R0 W0 /\ 0 <= R0 tail.
Proof.
have cf := aer_chart_cutoff_continuous cut.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
split.
- apply: (aer_real_integral_nonnegative (aer_total_measure tv)
    (radon_compact_integral_laws (aer_total_measure tv) (aer_total_radon tv) kw)).
  apply: (measure_almost_everywhere_mono (aer_total_measure tv) _
    (measure_almost_everywhere_true (aer_total_measure tv)))=> y _.
  exact (@aer_gaussian_weight_nonnegative R m x s sp f y (andP (aer_cutoff_values cut y)).1).
apply: (aer_real_integral_nonnegative (aer_total_measure tv)
    (radon_compact_integral_laws (aer_total_measure tv) (aer_total_radon tv) ke)).
apply: (measure_almost_everywhere_mono (aer_total_measure tv) _
    (measure_almost_everywhere_true (aer_total_measure tv)))=> y _.
exact (@aer_gaussian_weight_nonnegative R m x s sp eta y (aer_cutoff_positive cut y)).
Qed.
(** Source for [aer_gaussian_measure_balance]: blueprint lt:gaussian.
    The stress integral b is the tilt moment minus the radial moment.
    Use the same signed measure in the divergence comparison and
    in the logarithmic derivative. *)
Theorem aer_gaussian_measure_balance (b u0 v0 : R) :
  int stress b -> int bulk u0 -> int edge v0 ->
  `|signed rate + b| <= H0*(u0+R0 W0) + J0*(v0+R0 tail).
Proof.
move=> ib iu iv.
destruct (aer_lifted_gaussian_exists geo surface sp s1 cut) as [g [D lifted]].
destruct (aer_gaussian_stationarity geo setting sp cut lifted iu iv small mn ib q%:R)
  as [a [mass le]].
destruct aer_gaussian_measurable_patch as [nn mh pn ph].
have lo := aer_gaussian_divergence_mass geo surface sp cut lifted nn mh pn ph tv mass.
have [un vn] := aer_gaussian_error_nonnegative setting sp cut iu iv.
have [wn en0] := aer_gaussian_variation_moments.
exact (@aer_gaussian_combined_error R m n k d l t curved a (signed rate) b
  u0 v0 (R0 W0) (R0 tail) (aer_tube_curvature tube) (ltW (aer_gaussian_scale geo))
  tn (aer_gaussian_deviation geo) un vn wn en0 lo le).
Qed.
End GaussianMeasures.
