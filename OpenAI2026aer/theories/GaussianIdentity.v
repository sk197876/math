(** OpenAI (2026), Lemma 2.9. The Gaussian mass identity with
    a fixed cut-off on the parameter domain. *)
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
From OpenAI2026aer Require Import GaussianBalance GaussianStationarity GaussianAction
  GaussianMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianIdentity.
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
Local Notation c B0 := (aer_gaussian_error_constant m n k B0).
Local Notation moment r := (signed (aer_local_gaussian x r f)).
Local Notation mass r := (r^+2*(j*moment r)).
Local Notation deriv := (@has_real_curve_derivative R).

(** Source for [aer_gaussian_identity]: blueprint eq:lt:gaussian-curved.
    The tilt and radial integrals are i and z. The moment of the
    error measure is the sum of the bundle integral and the integral
    against the variation of the signed mass. The common volume
    factor j is the inverse m-th power of the physical scale.
    Multiplication by s converts the derivative to the derivative
    with respect to the logarithm of s. *)
Definition aer_gaussian_identity :=
  exists i z u0 v0 e b : R,
    [ /\ int (fun q0 => pull gg q0 * tilt q0) i,
      int (fun q0 => pull gg q0 * radial q0) z,
      int bulk u0, int edge v0 &
      [ /\ deriv (fun r => mass r) s
          ((s^+2*(2*(j*moment s) - j*i) + s^+2*(j*z) + e + b)/s),
        forall B0, 0 <= B0 -> d <= B0 * l ->
          `|e| <= s^+2 * (c B0 * (l+t)) * (j*(u0+R0 W0)),
        `|b| <= s^+2 * J0 * (j*(v0+R0 tail)) &
        curved = false -> d = 0 -> e = 0 ] ].

(** Source for [aer_gaussian_identity_proof]: blueprint lt:gaussian.
    The variation bound and the differentiated Gaussian integral
    use the same measures at all radii. *)
Theorem aer_gaussian_identity_proof : aer_gaussian_identity.
Proof.
have kn := aer_tube_curvature tube.
have lp := aer_gaussian_scale geo.
have dn := aer_gaussian_deviation geo.
have jn : 0 <= j by rewrite invr_ge0 exprn_ge0 ?ltW.
destruct (aer_gaussian_bundle_integrals geo tube setting sp cut)
  as [i [z [u0 [v0 [ii iz stress0 iu iv]]]]].
have high := aer_gaussian_measure_balance geo setting tv sp s1 cut mn tn small stress0 iu iv.
have [un vn] := aer_gaussian_error_nonnegative setting sp cut iu iv.
have [wn en0] := aer_gaussian_variation_moments geo tv sp cut.
have pu := addr_ge0 un wn; have pv := addr_ge0 vn en0.
destruct (@aer_gaussian_balance R m n k d l t curved (moment s) (signed rate) i z
  (u0+R0 W0) (v0+R0 tail) j s kn (ltW lp) tn dn jn pu pv high)
  as [e [b [eqn le lb flat]]].
exists i,z,u0,v0,e,b; split=> //; split=> //.
- have cf := aer_chart_cutoff_continuous cut.
  have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
  rewrite -eqn.
  exact (aer_gaussian_mass_derivative x ck cf fo na nr ha hr q%:R j sp).
- move=> B0 bn db.
  have coeff := aer_gaussian_combined_factor m n curved kn (ltW lp) tn dn bn db.
  exact (le_trans le (ler_wpM2r (mulr_ge0 jn pu) (ler_wpM2l (sqr_ge0 s) coeff))).
move=> no zero.
exact (flat (aer_gaussian_flat_factor m n k l t no zero)).
Qed.
End GaussianIdentity.
Section GaussianMassIdentity.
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

(** Source for [aer_lemma_2_9]: OpenAI (2026), Lemma 2.9,
    blueprint lt:gaussian and eq:lt:gaussian-curved. The same
    signed measure and its variation work for every centre,
    cut-off and radius. The quantity l+t bounds gamma on the
    part of the support used by the test. *)
Theorem aer_lemma_2_9 (q : nat) :
  (m <= n)%N ->
  exists (rho : set Y -> \bar R)
    (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
    (ha : is_measure (coord Ha)) (hr : is_radon_measure (coord Ha))
    (tv : aer_total_variation (aer_mass_action na nr ha hr q%:R) rho),
    forall (x : Y) (s h : R) (f eta : Y -> R) (df : T -> Hom T R^o) (t : R),
      0 < s -> s <= 1 -> aer_chart_cutoff x K h f eta df ->
      0 <= t -> (forall z, U z -> measure_support weight z ->
        patch (p z) -> N (z-p z) <= t) ->
      aer_gaussian_identity E l d tube Xi D0 curved tv x s f eta t.
Proof.
move=> mn.
destruct (aer_chart_variation_exists q setting chart ck ka (aer_gaussian_regular geo)
  (aer_gaussian_inverse geo) (aer_gaussian_map geo)) as [rho [na [nr [ha [hr tv]]]]].
exists rho,na,nr,ha,hr,tv; move=> x s h f eta df t sp s1 cut tn small.
exact (aer_gaussian_identity_proof geo tube setting tv sp s1 cut mn tn small).
Qed.
End GaussianMassIdentity.
