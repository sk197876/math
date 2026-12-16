(** OpenAI (2026), Lemma 2.9. Weighted pointwise comparisons
    with the actual integrands of Lemma 2.2. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianBundleBounds.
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
Variables (g : V -> V) (D : V -> H).
Hypothesis lifted : aer_lifted_gaussian S A K psi M E l d x s f eta g D.
Local Notation dg := (aer_gaussian_field_class lifted).
Local Notation off := (aer_gaussian_field_off lifted).
Local Notation H0 := (@aer_horizontal_test R n m S D).
Local Notation trace0 := (fun z : L => @aer_tilt_test R n m S D (base z) (plane z)).
Local Notation height := (fun z : L => N (pos z - base z)).
Local Notation dn := (@aer_normal_derivative R n m S D0).
Local Notation err := (aer_variation_density tube g D D0).
Local Notation factor t := (@aer_gaussian_geometric_factor R m k t d l).

(** Source for [aer_gaussian_bundle_weight]: blueprint lt:gaussian.
    The two Gaussian weights are nonnegative, also off the patch. *)
Lemma aer_gaussian_bundle_weight z :
  0 <= pull W0 z /\ 0 <= pull tail z.
Proof.
case: (pselect (patch (base z)))=> pz.
- rewrite !(aer_chart_lift_on _ _ pz); split.
  + exact (@aer_gaussian_weight_nonnegative R m x s sp f _
      (andP (aer_cutoff_values cut _)).1).
  exact (@aer_gaussian_weight_nonnegative R m x s sp eta _ (aer_cutoff_positive cut _)).
by rewrite !(aer_chart_lift_off _ _ pz).
Qed.

(** Source for [aer_gaussian_bundle_stress]: blueprint
    eq:lt:gaussian-curved. The pointwise comparison on the chart
    includes all planes, in particular the tangent plane of V. *)
Lemma aer_gaussian_bundle_stress z :
  `|trace0 z - stress z| <= 6*d*bulk z + 4*edge z.
Proof.
case: (pselect (patch (base z)))=> pz.
- have [y ky eqn] := pz.
  have inv : phi (base z) = y by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
  destruct (aer_gaussian_field_estimates lifted ky) as [_ _ _ le].
  rewrite eqn in le.
  have bound := le _ (aer_tangent_planeE surface (into z)) (plane z).
  rewrite !(aer_chart_lift_on _ _ pz) inv.
  apply: (le_trans bound).
  have [wn tn] := aer_gaussian_bundle_weight z.
  rewrite !(aer_chart_lift_on _ _ pz) inv in wn tn.
  have rn := addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 6)
    (aer_gaussian_deviation geo)) wn) (mulr_ge0 (ler0n R 4) tn).
  have wn' : 0 <= ref z := @aer_tube_weight_nonnegative R n m S U Xi D0 curved z.
  have ew : tilt z <= en z by rewrite lerDl.
  apply: (le_trans (ler_wpM2l rn ew)).
  by rewrite mulrDl !mulrA.
have zero := @aer_tilt_test_off R n m S g D surface dg patch
  (aer_gaussian_patch geo).1 off _ (plane z) (into z) pz.
by rewrite zero !(aer_chart_lift_off _ _ pz) !mul0r !mulr0 subr0 normr0 addr0.
Qed.
(** Source for [aer_gaussian_bundle_geometry]: blueprint
    eq:lt:gaussian-curved. The height bound is required only on
    the part of the support over the compact patch. *)
Lemma aer_gaussian_bundle_geometry (t : R) z :
  curved = true -> (patch (base z) -> height z <= t) ->
  err z <= factor t * bulk z + 8*edge z.
Proof.
move=> curved0 small.
case: (pselect (patch (base z)))=> pz.
- have [y ky eqn] := pz.
  have inv : phi (base z) = y by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
  have [wn tn] := aer_gaussian_bundle_weight z.
  rewrite !(aer_chart_lift_on _ _ pz) inv in wn tn *.
  destruct (aer_gaussian_field_estimates lifted ky) as [size op _ _].
  rewrite eqn in size op.
  apply: (@aer_gaussian_geometric_error R m k (aer_tube_curvature tube)
    (height z) (tilt z) (ON (H0 (base z))) (ON (dn (base z))) (N (g (base z)))
    (ref z) l t d (W0 y) (tail y) (inner_norm_nonnegative hB _)
    (@aer_tube_thin R n m S U k tube (pos z) (set_valP z)) (small pz)
    (aer_tube_tilt_nonnegative tube z) _ (inner_norm_nonnegative hB _) size
    (aer_gaussian_deviation geo) wn tn op).
  rewrite /aer_tube_weight /aer_reference_weight curved0.
  apply: lerD; first by rewrite lerDl sqr_ge0.
  exact (lerXn2r 2 (hom_operator_norm_nonnegative hB hB basis _)
    (normr_ge0 _) (hom_space_operator_le
      (dn (base z) : inner_metric_space (hom_inner_productP hB hB basis)))).
have zero := aer_variation_density_off tube (aer_gaussian_patch geo).1 dg off D0 pz.
by rewrite zero !(aer_chart_lift_off _ _ pz) !mul0r !mulr0 addr0.
Qed.
End GaussianBundleBounds.
