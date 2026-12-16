(** OpenAI (2026), Lemma 2.10. The part of the horizontal test
    without a derivative of the height function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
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
  PatchLiftContinuity ChartPullback CompactPatchTest HeightCoordinates HeightFrame
  WeightedLift ShapeBound TubeStationarity HeightVectorBounds LiftOffset
  HeightGauge HeightFlux DivergenceOffset HorizontalComponents.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HorizontalRemainder.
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
Variables (a : T -> T) (Da : T -> Hom T T).
Hypotheses (da : is_norm_class_one_field NT NT setT a Da)
  (oa : forall y, ~ K y -> a y = 0).
Local Notation H0 := (@aer_horizontal_test R n m S).
Local Notation test := (@aer_tilt_test R n m S).
Local Notation size y := (NT (a y) + OT (Da y)).
Local Notation offset y := (6*d*size y).
Local Notation block y := (aer_horizontal_transport (E y) (F y) (Da y)).
Local Notation mass y := (tr (Da y)).
Local Notation stress y Q D :=
  (IP (aer_tilt_operator Q D) (block y)).
Variables (g : V -> V) (D : V -> H).
Hypothesis components : aer_horizontal_components S A K psi M E F l d a Da g D.
Local Notation field := (aer_components_regular components).
Local Notation off := (aer_components_off components).
Local Notation tang := (aer_components_tangent components).
Local Notation lift := (@aer_lift R n S Xi g).
Variable Y1 : V -> H.
Hypothesis dy : is_norm_class_one_field N N U lift Y1.
Hypothesis mn : (m <= n)%N.
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation gap := (fun z : L => N (pos z - base z)).
Local Notation horizontal := (fun z : L => IP (D (base z)) (tau (base z)) -
  test D (base z) (plane z)).
Local Notation actual := (fun z : L => IP (Y1 (pos z)) (P (plane z))).
Local Notation scaled := (aer_scaled_density tube Xi g D D0 curved l).
Local Notation c := (@aer_variation_constant R m k).
Local Notation err := (fun z : L => if curved then c * (l+gap z) * scaled z else 0).
Local Notation point := (fun z : L => phi (base z)).
Local Notation Q0 z := (aer_tangent_plane surface (into z)).
Local Notation target z := (mass (point z) - stress (point z) (Q0 z) (plane z)).

(** Source for [aer_horizontal_geometric_error]: blueprint
    lt:heighttests and item:lt:cv:scaled. Use the actual physical
    displacement in the bound for the lift. *)
Lemma aer_horizontal_geometric_error (z : L) :
  `|horizontal z - actual z| <= err z.
Proof.
have [high [tensor [dh [flat [curv _]]]]] := setting.
have df := @norm_class_one_differential _ _ _ _ _ _ _ _ field (base z) I.
have dY := norm_class_one_differential dy (set_valP z).
case: (pselect (curved = true))=> yes.
- apply: (le_trans (@aer_lift_error R n m S U k tube Xi g tensor D0 mn high dh curv tang
    (pos z) (D (base z)) (Y1 (pos z)) (set_valP z) df dY (plane z))).
  have le := aer_curved_scale_bound tube Xi g D D0 yes (aer_gaussian_scale geo) (lexx (gap z)).
  by rewrite {1}yes; exact le.
have no := negbTE (introN idP yes).
rewrite (@aer_flat_lift_identity R n m S U k tube Xi g tensor (flat no) D0 mn high dh
  tang (pos z) (D (base z)) (Y1 (pos z)) (set_valP z) df dY (plane z)) subrr normr0.
by rewrite no.
Qed.
(** Source for [aer_horizontal_trace_off]: blueprint lt:heighttests.
    Both tangential derivatives vanish off the patch. Use the
    estimate for the lift also at those points. *)
Lemma aer_horizontal_trace_off (z : L) :
  ~ patch (base z) -> actual z = 0.
Proof.
move=> out.
have cp := (aer_gaussian_patch geo).1.
have zero := @aer_base_divergence_off R m n S patch g D surface cp field off (base z) out.
rewrite /aer_base_divergence (asboolT (into z)) in zero.
have eqn := aer_tilt_test_off surface field cp off (plane z) (into z) out.
have vanish := @aer_horizontal_off R n m S g D surface field patch cp off _ (into z) out.
have num : ON 0 = 0 := real_seminorm_zero (@euclidean_operator_norm_is_norm R n n).1.
have le := aer_horizontal_geometric_error z.
have cost : err z = 0.
  rewrite /aer_scaled_density vanish num (off (into z) out) inner_norm0 mulr0
    add0r mulr0 mulr0.
  by case: curved.
rewrite zero eqn cost subrr sub0r normrN normr_le0 in le.
exact (eqP le).
Qed.

(** Source for [aer_horizontal_component_error]: blueprint
    eq:lt:height-horizontal, conversion to chart coordinates.
    The tilt multiplies the error in the horizontal block. *)
Lemma aer_horizontal_component_error (z : L) :
  patch (base z) ->
  `|horizontal z - target z| <=
    n%:R * (2*d*NT (a (point z))) + offset (point z)*tilt z.
Proof.
move=> pz.
have [y ky eqn] := pz.
have inv : point z = y by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
destruct (aer_components_bounds components ky) as [_ _ div le].
rewrite eqn in div le.
have high := le _ (aer_tangent_planeE surface (into z)) (plane z).
rewrite inv.
apply: (le_trans _ (lerD div high)).
have split (b c u v : R) : b-c-(u-v) = b-u-(c-v) by ring.
rewrite split.
exact (ler_normB _ _).
Qed.
(** Source for [aer_horizontal_trace_error]: blueprint lt:heighttests.
    The covariant bound appears as the first summand. The other
    two terms come from the change to coordinates. *)
Theorem aer_horizontal_trace_error (z : L) :
  patch (base z) ->
  `|actual z - target z| <= err z +
    (n%:R * (2*d*NT (a (point z))) + offset (point z)*tilt z).
Proof.
move=> pz.
have step (r s t : R) : `|r-t| <= `|s-r| + `|s-t|.
  rewrite -{1}[r](subrK s) -addrA -[s-r]opprB normrN; exact (ler_normD _ _).
exact (le_trans (step _ _ _)
  (lerD (aer_horizontal_geometric_error z) (aer_horizontal_component_error pz))).
Qed.

(** Source for [aer_flat_horizontal_trace]: blueprint
    eq:lt:height-horizontal, horizontal part of the trace. *)
Lemma aer_flat_horizontal_trace (z : L) :
  curved = false -> d = 0 -> patch (base z) -> actual z = target z.
Proof.
move=> no zero pz.
have le := aer_horizontal_trace_error pz.
rewrite no zero !mulr0 !mul0r !mulr0 !add0r normr_le0 subr_eq0 in le.
exact (eqP le).
Qed.
End HorizontalRemainder.
