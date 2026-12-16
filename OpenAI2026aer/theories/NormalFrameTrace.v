(** OpenAI (2026), Lemma 2.10. Trace of the derivative of
    the normal frame on the tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal NormDifferentialLinear ProductInnerDifferential NormBoundedLinearTopology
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
  WeightedLift ShapeBound TubeStationarity HeightGauge HeightFlux HeightVectorBounds NormalFrame NormalNearest.
From Federer Require Import NormLinearDomainLaws.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrameTrace.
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

Local Notation BT := (@euclidean_inner_product R m).
Local Notation OX := (@euclidean_operator_norm R m j).
Local Notation OV := (@euclidean_operator_norm R j j).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV).
Local Notation c := (if curved then C0 else 0).
Local Notation zeta := (aer_scaled_height S l Z).
Local Notation Q z := (P (plane z)).
Local Notation point := (fun z : L => phi (base z)).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation kc := (if curved then k else 0).

Hypothesis frame : aer_normal_frame S W K psi curved Z C0 I0 DI0.
Local Notation mixed z := (hom_comp (Z (base z)) (hom_comp (Q z) (E (point z)))).
Hypothesis gauge : aer_height_gauge S K psi l curved Z DZ C0.
Hypothesis di : is_norm_class_one_field N oz W0 I0 DI0.
Local Notation hm := (aer_mean_field Xi).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation hb := (inner_bilinear hB).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j n)).

(** Source for [aer_normal_frame_derivative]: blueprint eq:lt:normal-error,
    eq:st:allard-b. Differentiate the vanishing of the tangential
    component of each linear combination of the frame vectors. *)
Theorem aer_normal_frame_derivative (y : V) :
  patch y -> forall a w, Tan y a -> Tan y w -> forall v,
  B (DI0 y a v) w = -B (Xi y a w) (I0 y v).
Proof.
move=> py a w ta tw v.
have [_ [tensor _]] := setting.
have sy := (aer_gaussian_patch geo).2 _ py.
have wy : W y.
  have [u ku eqn] := py.
  by rewrite -eqn; exact (norm_coordinate_backward_membership chart (ka ku)).2.
have [W1 [G0 [wy1 [cg agree]]]] :=
  @aer_tangent_projector_class R n m 0 S surface y sy.
have [D1 dg] := (@norm_class_firstP R V H N ON GN GO W1 G0).1 cg.
have dg1 := norm_class_one_differential dg wy1.
have div := norm_class_one_differential di (@sw y sy).
have [L0 [dl eval0]] := @aer_fixed_differential R Z0 V NZ N GZ GN oz gz op
  V N GN W0 I0 y (DI0 y) v div.
pose O := (W1 `&` W0 `&` W)%classic.
have ii : norm_domain_interior N O y := norm_domain_intersection_interior
  (norm_domain_intersection_interior (norm_differential_interior dg1)
    (norm_differential_interior dl)) (norm_differential_interior (aer_gaussian_inverse geo wy)).
have dgO := norm_differential_restrict (fun x (hx : O x) => hx.1.1) ii dg1.
have dlO := norm_differential_restrict (fun x (hx : O x) => hx.1.2) ii dl.
have [D [dd prod]] := @aer_apply_differential R V V N N GN GN ON GO
  (@aer_endomorphism_norm R n) V N GN O _ _ _ _ _ dgO dlO.
have zero x (sx : S x) (ox : O x) : G0 x (I0 x v) = 0.
  by rewrite -(agree x sx ox.1.1).2 (aer_frame_normal_range frame sx ox.2).
have van := @aer_relative_derivatives_agree R n S V N GN (fun _ => 0)
  O O (fun x => G0 x (I0 x v)) (fun _ => 0) y D 0 sy
  (fun x sx ox => esym (zero x sx ox)) (fun _ _ _ => erefl) dd
  (@norm_differential_constant R V V N N GN GN O y 0 ii) a ta.
rewrite prod eval0 -(agree y sy wy1).2 hom_zeroE in van.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [_ formula] := @km_3_1_projector_differential_pairings R n m S W1 G0 y (D1 y) b
  surface sy (fun x sx wx => esym (agree x sx wx).2) dg1 form.
have pair := formula a (I0 y v) w.
have vanish : Xi y a (I0 y v) = 0.
  by rewrite -(aer_tensor_projected tube tensor sy) (aer_frame_normal_range frame sy wy)
    (lin0 (hom_linear _)).
rewrite -!(@tensor y sy b form) (height_projector_fixed surface sy ta)
  vanish (bil0l hb) add0r in pair.
have eqn := congr1 (fun u => B u w) van.
rewrite /= (bilDl hb) pair (@mk2_4_2_tangent_projector_self_adjoint R n m S y surface sy)
  (height_projector_fixed surface sy tw) (bil0l hb) in eqn.
by move: eqn; lra.
Qed.

(** Source for [aer_normal_frame_tangent_trace]: blueprint eq:lt:normal-error.
    The trace in an orthonormal tangent frame gives the mean
    curvature pairing with its sign. *)
Theorem aer_normal_frame_tangent_trace (y : V) (v : Z0) (D : H) :
  (m <= n)%N -> patch y ->
  (forall a, Tan y a -> D a = DI0 y a v) ->
  IP D (tau y) = -B (hm y) (I0 y v).
Proof.
move=> mn py eqn.
have [_ [tensor _]] := setting.
have sy := (aer_gaussian_patch geo).2 _ py.
have [u [orth fr fixed tang unit]] := @aer_tangent_frame R n m S y surface sy.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have mean := @aer_mean_field_value R n m S Xi mn surface tensor y sy.
have h := @aer_mean_trace R n m S y surface sy b (hm y) form mean u orth fr.
rewrite fr frame_projector_hom_inner h (inner_symmetric hB _ (I0 y v))
  (inner_sumr hB) -sumrN.
apply: eq_bigr=> i _.
by rewrite (eqn _ (tang i)) (aer_normal_frame_derivative py (tang i) (tang i))
  (@tensor y sy b form) fixed (inner_symmetric hB).
Qed.
End NormalFrameTrace.
