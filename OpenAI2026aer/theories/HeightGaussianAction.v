(** OpenAI (2026), Lemma 2.10. A common compact carrier for the
    Gaussian measures in the normal coordinates of a fixed chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity
  NormRegularityOperations InnerMetric InnerNorm InnerCauchy InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerProductUP
  InnerProductLaws TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps PushforwardMeasurableSets
  RealCurveDerivativeUP BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic
  RadonBorelRegularity HausdorffClosedCoverAgreement MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic BVCurveMeasurable.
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
  PatchLiftContinuity ChartPullback CompactPatchTest HeightCoordinates HeightFrame
  WeightedLift ShapeBound TubeStationarity HeightVectorBounds LiftOffset HeightGauge
  HeightFlux DivergenceOffset HorizontalComponents HorizontalRemainder RealIntegrals
  IntegralCauchy GaussianBundle GaussianBundleBounds GaussianIntegralBounds
  ProjectedBorel ChartVariation GaussianBalance GaussianStationarity GaussianAction
  GaussianMeasures CompactCoordinates HeightGaussianDerivative HeightGaussianMass
  HeightAction ContactAction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import LocalRealDerivativeAgreement.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightGaussianAction.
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

Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation Nor y := (inner_normal_cone N B S y).
Variables (W0 : set X) (Z : V -> ZH) (DZ : V -> Hom V ZH) (C0 : R).
Hypotheses (sw : S `<=` W0) (dz : is_norm_class_one_field N ZN W0 Z DZ).
Local Notation height := (aer_height_coordinates S Z).
Local Notation disp := (fun x : V => x - p x).
Hypothesis gauge : aer_height_gauge S K psi l curved Z DZ C0.
Local Notation zeta := (aer_scaled_height S l Z).
Local Notation Q z := (P (plane z)).
Local Notation z0 := (fun z : L => disp (pos z)).

Local Notation val z := (zeta (pos z)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation BT := (@euclidean_inner_product R m).
Local Notation point := (fun z : L => phi (base z)).
Local Notation Q0 z := (aer_tangent_plane surface (into z)).
Variables (x : Y) (h : R) (f eta : Y -> R) (df : T -> Hom T R^o).
Hypothesis cut : aer_chart_cutoff x K h f eta df.
Local Notation Gf s := (aer_local_gaussian x s f).
Local Notation Jf s := (aer_local_rate x s f).
Local Notation D := (@has_real_curve_derivative R).
Local Notation XZ := (inner_metric_space hZ).
Local Notation height0 := (fun z : L => (val z : XZ)).
Local Notation J0 := (@aer_height_action R [the topologicalType of L]
  [the topologicalType of XZ] V0).
Local Notation A0 := (fun s : R => J0 (pull (Gf s)) height0).
Local Notation B0 := (fun s : R => J0 (pull (Jf s)) height0).
Local Notation one := (fun _ : XZ => (1 : R)).
Local Notation area := ((U `&` measure_support weight) `&` (p @^-1` patch)).
Local Notation carrier := (height0 @` ((fun z : L => pos z) @^-1` area)).

(** Source for [aer_height_gaussian_carrier]: blueprint
    eq:lt:height-gaussian. Properness on the support is used only
    above the compact patch of the surface. *)
Lemma aer_height_gaussian_carrier : compact carrier.
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper dp]]]]]]]] := setting.
have [cp ps] := aer_gaussian_patch geo.
have au : area `<=` U by move=> y [[uy _] _].
have pre := @allard_local_compact_preimage R n m U area (@proper patch cp ps) au.
have ch := aer_scaled_height_continuous geo tube setting sw dz gauge.
exact (continuous_compact (continuous_subspaceT ch) pre).
Qed.

(** Source for [aer_height_gaussian_action]: blueprint eq:lt:height-gaussian.
    For a fixed continuous test, the integral and its logarithmic
    derivative are both given by integration over the bundle. *)
Lemma aer_height_gaussian_action (s : R) (a : XZ -> line) :
  0 < s -> continuous a ->
  [ /\ int (fun z => pull (Gf s) z * a (val z)) (A0 s a),
    int (fun z => pull (Jf s) z * a (val z)) (B0 s a) &
    D (fun r => A0 r a) s (B0 s a / s) ].
Proof.
move=> sp ca.
have ch := aer_scaled_height_continuous geo tube setting sw dz gauge.
have cv : continuous (fun z : L => a (val z)) := continuous_function_composition ch ca.
have off y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
destruct (aer_bundle_gaussian_differentiation geo tube setting x
  (aer_chart_cutoff_continuous cut) off cv) as [i [j0 law]].
have eqn r (rp : 0 < r) : A0 r a = i r.
  exact (@aer_height_action_value R [the topologicalType of L] [the topologicalType of XZ]
    V0 (pull (Gf r)) height0 a (i r) (law r rp).1).
destruct (law s sp) as [ii [ij diff]].
have v : B0 s a = j0 s.
  exact (@aer_height_action_value R [the topologicalType of L] [the topologicalType of XZ]
    V0 (pull (Jf s)) height0 a (j0 s) ij).
split.
- by rewrite (eqn _ sp).
- by rewrite v.
rewrite v; apply: (@real_derivative_neighbourhood_agreement R i _ s s _ sp _ diff).
move=> r; rewrite ltr_norml=> /andP[lo _]; rewrite ltrBrDl addrN in lo.
exact (esym (eqn r lo)).
Qed.

(** Source for [aer_height_gaussian_bound]: blueprint
    eq:lt:height-gaussian. The total weighted mass bounds the
    integral of a test of absolute value at most one. *)
Theorem aer_height_gaussian_bound (s : R) : 0 < s ->
  @aer_contact_action R [the topologicalType of XZ] carrier (A0 s) (A0 s one).
Proof.
move=> sp.
have var := setting.2.2.2.2.2.1.1.
apply: (@aer_height_action_bound R [the topologicalType of L] [the topologicalType of XZ]
  V0 var.1 var.2 (pull (Gf s)) height0 carrier).
- move=> z; case: (pselect (patch (base z)))=> pz.
  + rewrite (aer_chart_lift_on _ _ pz) /aer_local_gaussian.
    exact (mulr_ge0 (andP (aer_cutoff_values cut _)).1 (ltW (aer_gaussian_positive x m sp _))).
  by rewrite (aer_chart_lift_off _ _ pz).
- move=> z sz out; apply: aer_chart_lift_off=> pz; apply: out.
  exists z; last by [].
  exact (conj (@aer_bundle_support R n m U V0 var z sz) pz).
move=> a ca; have [ia _ _] := aer_height_gaussian_action sp ca; exact ia.
Qed.
End HeightGaussianAction.
