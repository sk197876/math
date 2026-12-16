(** OpenAI (2026), Lemma 2.10. Divergence, tilt and covariant
    differential of a horizontal test in coordinates. *)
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
  HeightGauge HeightFlux DivergenceOffset.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HorizontalComponents.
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

(** Source for [aer_horizontal_components]: blueprint lt:heighttests,
    eq:lt:height-horizontal. The estimate on the divergence
    involves only the value of a. *)
Record aer_horizontal_components (g : V -> V) (D : V -> H) : Prop := {
  aer_components_regular : is_norm_class_one_field N N setT g D;
  aer_components_off : forall z, S z -> ~ patch z -> g z = 0;
  aer_components_tangent : forall z, S z -> Tan z (g z);
  aer_components_values : forall y, A y -> g (psi y) = M y (a y);
  aer_components_bounds : forall y, K y ->
    [ /\ N (g (psi y)) <= 2 * l*NT (a y),
      ON (H0 D (psi y)) <= OT (Da y) + offset y,
      `|IP (D (psi y)) (tau (psi y)) - mass y| <= n%:R * (2*d*NT (a y)) &
      forall Q : G, P Q = tau (psi y) -> forall B0 : G,
        `|test D (psi y) B0 - stress y Q B0| <= offset y * aer_tilt Q B0 ]
}.

(** Source for [aer_horizontal_components_exist]: blueprint
    eq:lt:height-horizontal. Extend the tangent field and compute
    its derivative on vectors in the image of the parametrisation. *)
Theorem aer_horizontal_components_exist :
  exists g D, aer_horizontal_components g D.
Proof.
have ca := (@norm_class_firstP R T T NT NT GT GT setT a).2 (ex_intro _ _ da).
have [g [D [dg off tang rep]]] := aer_parametric_field chart
  (aer_gaussian_regular geo) (aer_gaussian_inverse geo) (aer_gaussian_map geo)
  (aer_gaussian_neighbourhood geo) ck ka ca oa.
exists g,D; constructor=> // y ky.
have ay := ka ky.
have sy := (norm_coordinate_backward_membership chart ay).1.
have [B0 dM] := (@norm_class_firstP R T J NT OJ GT GJ A _).1 (aer_gaussian_regular geo).
have dmy := norm_class_one_differential dM ay.
have rule := aer_parametric_field_derivative (aer_gaussian_regular geo)
  (aer_gaussian_map geo) rep ay (norm_class_one_differential dg I)
  (norm_class_one_differential da I) dmy.
have second := aer_gaussian_second geo ky dmy.
have [inv _ image] := @aer_chart_tangent R m n S W A phi psi chart C M
  (aer_gaussian_inverse geo) (aer_gaussian_map geo) y ay.
have fixed v : tau (psi y) (M y v) = M y v.
  apply: (height_projector_fixed surface sy); rewrite image; by exists v.
have lo : NT (a y) <= size y by rewrite lerDl; exact: hom_operator_norm_nonnegative.
have hi : OT (Da y) <= size y by rewrite lerDr inner_norm_nonnegative.
have none v : NT (Da y v - Da y v) <= 0*NT v by rewrite subrr inner_norm0 mul0r.
have op (Q : G) (eq : P Q = tau (psi y)) :
    ON (aer_tangent_block Q (D (psi y)) - block y) <= offset y.
  have le := aer_horizontal_product (aer_gaussian_frame geo ky eq)
    (aer_gaussian_metric geo surface ky eq) second rule lo hi (lexx 0) none.
  by rewrite mulr0 addr0 in le.
pose Q := aer_tangent_plane surface sy.
have eqn : P Q = tau (psi y) := aer_tangent_planeE surface sy.
split.
- by rewrite (rep _ ay); exact (aer_gaussian_upper geo ky _).
- exact (aer_horizontal_size_error (aer_gaussian_frame geo ky eqn) (op Q eqn)).
- exact (aer_chart_divergence_offset (aer_gaussian_metric geo surface ky eqn) fixed inv second rule).
move=> Q0 eq0 B1.
rewrite /aer_tilt_test /aer_horizontal_test -eq0.
exact (aer_horizontal_tilt_error (op Q0 eq0) B1).
Qed.
End HorizontalComponents.
