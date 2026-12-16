(** OpenAI (2026), Lemma 2.10. Differential of the scaled height
    with respect to the original normal frame. *)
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
  WeightedLift ShapeBound TubeStationarity.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightGauge.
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

(** Source for [aer_scaled_height]: blueprint eq:st:coordinates.
    Z is the transpose of the normal frame on the surface. *)
Definition aer_scaled_height (q : V) := l^-1 *: height q.

(** Source for [aer_height_gauge]: blueprint eq:st:gauge-bound,
    eq:lt:horizontal-height-error. The normal component of the
    derivative of the frame has a factor l. *)
Record aer_height_gauge : Prop := {
  aer_height_connection_bound : 0 <= C0;
  aer_height_frame_bounds : aer_frame_estimates S Z DZ patch C0 curved;
  aer_height_connection : forall y, patch y -> forall a, Tan y a ->
    forall z, Nor y z -> NZ (DZ y a z) <=
      (if curved then C0 else 0) * l*N a*N z
}.

Hypothesis gauge : aer_height_gauge.

(** Source for [aer_scaled_height_field]: blueprint lt:heighttests.
    The formula evaluates the derivative on l times an ambient
    vector. It is valid along the zero section. *)
Theorem aer_scaled_height_field :
  exists Y0 : V -> ZH, is_norm_class_one_field N NZ U aer_scaled_height Y0 /\
    forall q, U q -> patch (p q) -> forall v,
      Y0 q (l *: v) = DZ (p q) (P0 q v) (disp q) + Z (p q) v.
Proof.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have [Y1 [dy rule]] := aer_height_coordinates_field tube sw dz dp.
have cy := (@norm_class_firstP R V Z0 N NZ GN GZ U height).2 (ex_intro _ _ dy).
have scaled := norm_class_scale l^-1 cy.
have [Y0 dy0] := (@norm_class_firstP R V Z0 N NZ GN GZ U aer_scaled_height).1 scaled.
exists Y0; split=> // q uq pq v.
have ds := norm_differential_scale GN GZ l^-1 (norm_class_one_differential dy uq).
have eqn := norm_differential_unique GN GZ (norm_class_one_differential dy0 uq) ds.
have lp := aer_gaussian_scale geo.
have tang := aer_nearest_tangent tube (norm_class_one_differential dp uq) v.
rewrite eqn (linZ (hom_linear _)) (linZ (hom_eval_linear _)) scalerA
  mulfV ?(gt_eqF lp) // scale1r (rule _ _ uq) (linB (hom_linear (Z (p q)))).
by rewrite (aer_frame_normal (aer_height_frame_bounds gauge) pq tang) subr0.
Qed.
Local Notation c := (if curved then C0 else 0).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation turn := (fun q v : V => DZ (p q) (P0 q v) (disp q)).

(** Source for [aer_gauge_height_error]: blueprint eq:lt:normal-error.
    The displacement is normal and the derivative of the
    projection is tangent. Only the normal connection occurs. *)
Lemma aer_gauge_height_error (q v : V) :
  U q -> patch (p q) ->
  NZ (turn q v) <= 2*c * l*N (disp q)*N v.
Proof.
move=> uq pq.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have lp := aer_gaussian_scale geo.
have pn := aer_height_connection_bound gauge.
have cn : 0 <= c by case: curved.
have tang := aer_nearest_tangent tube (norm_class_one_differential dp uq) v.
have le := aer_height_connection gauge pq tang (aer_tube_normal tube uq).
have hi := aer_nearest_lengths tube dp v uq.
apply: (le_trans le).
apply: (le_trans (ler_wpM2r (inner_norm_nonnegative hB _)
  (ler_wpM2l (mulr_ge0 cn (ltW lp)) hi.1))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_gauge_weight]: blueprint
    eq:lt:horizontal-height-error. The flat case requires no
    estimate of the displacement by the reference weight. *)
Lemma aer_gauge_weight (z : L) (v : V) :
  patch (base z) ->
  NZ (turn (pos z) v) <= 2*C0 * l*Num.sqrt (ref z)*N v.
Proof.
move=> pz.
have pn := aer_height_connection_bound gauge.
have lp := aer_gaussian_scale geo.
have high := @aer_height_frame_weight R n m S U C0 curved pn Xi D0 z.
apply: (le_trans (@aer_gauge_height_error (pos z) v (set_valP z) pz)).
apply: (ler_wpM2r (inner_norm_nonnegative hB v)).
rewrite ![2*_ * l]mulrAC -!mulrA.
exact (ler_wpM2l (ler0n R 2) (ler_wpM2l (ltW lp) high)).
Qed.
End HeightGauge.
