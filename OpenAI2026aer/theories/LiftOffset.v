(** OpenAI (2026), Lemma 2.10. Difference of the lifted horizontal
    field and its value in the isometric frame. *)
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
  PatchLiftContinuity ChartPullback CompactPatchTest HeightCoordinates HeightFrame
  WeightedLift ShapeBound TubeStationarity.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

From Federer Require Import AdjointLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section LiftOffset.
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
Variable g : V -> V.
Local Notation lift := (@aer_lift R n S Xi g).
Local Notation c := (if curved then k else (0:R)).
Local Notation disp := (fun x : V => x - p x).

(** Source for [aer_lift_offset]: blueprint eq:lt:horizontal-height-error.
    The second fundamental form vanishes in the flat case even
    when the curvature bound chosen for the tube is positive. *)
Lemma aer_lift_offset (x : V) :
  U x -> N (lift x - g (p x)) <= c*N (disp x)*N (g (p x)).
Proof.
move=> ux.
have [_ [tensor [_ [flat [_ [_ [_ [_ dp]]]]]]]] := setting.
have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [D [L0 [_ _ _ pair [curv _ _ _ _]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (P0 x)
    (norm_class_one_differential dp ux) b form.
have shape v w : B (D v) w = B (Xi (p x) v w) (disp x).
  by rewrite (@tensor _ sy b form) pair.
rewrite (aer_lift_value g shape) addrAC subrr add0r inner_normN.
case: curved flat=> flat.
- have [/andP[_ high] _] := aer_tube_form_norm tube ux form.
  apply: (le_trans (hom_operator_norm_bound hB hB basis _ _)).
  exact (ler_wpM2r (inner_norm_nonnegative hB _) (le_trans curv
    (ler_wpM2r (inner_norm_nonnegative hB _) high))).
have zero : D (g (p x)) = 0.
  apply: (inner_vectors_ext hB)=> w.
  by rewrite (inner_symmetric hB) shape (flat erefl _ sy) (bil0l (inner_bilinear hB))
    (bil0r (inner_bilinear hB)).
by rewrite zero inner_norm0 !mul0r.
Qed.
(** Source for [aer_horizontal_offset]: blueprint
    eq:lt:horizontal-height-error. Divide the physical lift by l
    before comparing it with the horizontal frame vector. *)
Theorem aer_horizontal_offset (x : V) (y a : T) :
  U x -> K y -> g (p x) = M y a ->
  N (l^-1 *: lift x) <= 4*NT a /\
  N (l^-1 *: lift x - E y a) <= (d+2*c*N (disp x))*NT a.
Proof.
move=> ux ky rep.
have [_ [tensor [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have lp := aer_gaussian_scale geo.
have ip : 0 < l^-1 by rewrite invr_gt0.
have cn : 0 <= c by case: curved; [exact (aer_tube_curvature tube) | exact: lexx].
have bound := aer_gaussian_upper geo ky a.
rewrite -rep in bound.
split.
- have le := le_trans (aer_weighted_lift_length tube g tensor dp ux)
    (ler_wpM2l (ler0n R 2) bound).
  rewrite inner_normZ (gtr0_norm ip) mulrC ler_pdivrMr //.
  apply: (le_trans le).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have le := le_trans (@aer_lift_offset x ux)
  (ler_wpM2l (mulr_ge0 cn (inner_norm_nonnegative hB _)) bound).
have diff := aer_gaussian_centred geo ky a.
rewrite -rep in diff.
rewrite -(ler_pM2l lp) -[l in l * N _]gtr0_norm // -inner_normZ
  scalerBr scalerA mulfV ?(gt_eqF lp) // scale1r.
rewrite -[lift x](subrK (g (p x))) -addrA.
apply: (le_trans (inner_norm_triangle hB _ _)).
apply: (le_trans (lerD le diff)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End LiftOffset.
