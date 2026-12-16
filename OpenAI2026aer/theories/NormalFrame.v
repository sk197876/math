(** OpenAI (2026), Lemma 2.10. The normal frame and the mixed
    block of the projection of the varifold plane. *)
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
  WeightedLift ShapeBound TubeStationarity HeightGauge HeightFlux HeightVectorBounds.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrame.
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

(** Source for [aer_normal_frame]: blueprint eq:st:gauge,
    eq:st:chart-bound. The field I0 is the isometric frame.
    Its adjoint Z gives the normal coordinates. *)
Record aer_normal_frame : Prop := {
  aer_frame_normal_range : forall x, S x -> W x -> forall v, tau x (I0 x v) = 0;
  aer_normal_frame_adjoint : forall x, patch x -> forall v w,
    B (I0 x v) w = BZ v (Z x w);
  aer_normal_frame_isometry : forall x, patch x -> forall v w,
    B (I0 x v) (I0 x w) = BZ v w;
  aer_normal_frame_bound : forall x, patch x -> forall a, Tan x a ->
    forall v, N (DI0 x a v) <= c*N a*NZ v
}.

Hypothesis frame : aer_normal_frame.
Local Notation mixed z := (hom_comp (Z (base z)) (hom_comp (Q z) (E (point z)))).

(** Source for [aer_normal_frame_length]: blueprint eq:st:gauge.
    The norm in normal coordinates is the Euclidean norm. *)
Lemma aer_normal_frame_length x : patch x -> forall v, N (I0 x v) = NZ v.
Proof.
move=> px v.
by apply: inner_norm_value; [exact: inner_norm_nonnegative |
  rewrite inner_norm_sqr (aer_normal_frame_isometry frame px)].
Qed.

(** Source for [aer_normal_horizontal_frame]: blueprint eq:lt:height-normal.
    Use the frame at the inverse image of the base point. *)
Lemma aer_normal_horizontal_frame z :
  patch (base z) ->
  aer_horizontal_frame (aer_tangent_plane surface (into z)) (E (point z)) (F (point z)).
Proof.
move=> pz.
have ky : K (point z).
  have [y ky eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
have at0 : psi (point z) = base z.
  have [y ky' eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky')).
apply: (aer_gaussian_frame geo ky).
by rewrite at0 aer_tangent_planeE.
Qed.

(** Source for [aer_normal_mixed_pairing]: blueprint eq:lt:height-normal.
    Move the two isometric frames and the orthogonal projection
    to the other argument of the inner product. *)
Lemma aer_normal_mixed_pairing z :
  patch (base z) -> forall v a,
  BT a (F (point z) (Q z (I0 (base z) v))) = BZ v (mixed z a).
Proof.
move=> pz v a.
by rewrite (aer_horizontal_adjoint (aer_normal_horizontal_frame pz))
  -(orthogonal_projector_symmetric (projection_grassmannP (plane z)))
  (inner_symmetric hB) (aer_normal_frame_adjoint frame pz) !hom_compE.
Qed.

(** Source for [aer_normal_mixed_norm]: blueprint eq:lt:height-normal.
    The norm of the mixed block bounds the tangential component of
    the projection of a normal vector. *)
Lemma aer_normal_mixed_norm z :
  patch (base z) -> forall v,
  N (tau (base z) (Q z (I0 (base z) v))) <= NZ v * OX (mixed z).
Proof.
move=> pz v.
have hor := aer_normal_horizontal_frame pz.
rewrite -(aer_horizontal_projection hor) (aer_horizontal_length hor).
pose a := F (point z) (Q z (I0 (base z) v)).
have on := hom_operator_norm_nonnegative hA hZ (@coordinate_basisP R m) (mixed z).
have vn := inner_norm_nonnegative hZ v.
case: (ltP 0 (NT a))=> [ap|an]; last exact (le_trans an (mulr_ge0 vn on)).
rewrite -(ler_pM2r ap) -expr2 inner_norm_sqr aer_normal_mixed_pairing //.
apply: (le_trans (inner_cauchy_upper hZ _ _)).
rewrite -mulrA.
exact (ler_wpM2l vn (hom_operator_norm_bound hA hZ (@coordinate_basisP R m) (mixed z) a)).
Qed.
End NormalFrame.
