(** OpenAI (2026), Lemma 2.10. Restriction of the differential
    of the nearest point projection to tangent vectors. *)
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

Section NormalNearest.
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


(** Source for [aer_effective_nearest_tube]: blueprint eq:lt:normal-error.
    The second fundamental form vanishes on a flat reference. *)
Lemma aer_effective_nearest_tube : @aer_nearest_tube R n m S U kc.
Proof.
have [_ [tensor [_ [flat _]]]] := setting.
case eqn : curved; first exact tube.
exact (@aer_flat_tube R n m S U k tube Xi tensor (flat eqn)).
Qed.

(** Source for [aer_normal_nearest_bounds]: blueprint lt:new-nearest,
    eq:lt:normal-error. Both bounds retain the length of the
    tangential component of the argument. *)
Theorem aer_normal_nearest_bounds (x : V) :
  U x -> forall w,
  N (P0 x w) <= 2*N (tau (p x) w) /\
  N (P0 x w - tau (p x) w) <= 2*kc*N (disp x)*N (tau (p x) w).
Proof.
move=> ux w.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [A0 [L0 [_ _ _ _ [bound small _ inv' formula]]]] :=
  @aer_nearest_differential R n m S U kc aer_effective_nearest_tube
    x ux (P0 x) (norm_class_one_differential dp ux) b form.
have [/andP[_ high] _] := aer_tube_form_norm aer_effective_nearest_tube ux form.
have op := le_trans bound (ler_wpM2r (inner_norm_nonnegative hB _) high).
have [_ l0 err] := @aer_shape_inverse_norms R n A0 small L0 inv'.
pose v := tau (p x) w.
pose idV := hom_of_linear (linear_id V).
have vn := inner_norm_nonnegative hB v.
rewrite formula hom_compE.
split.
- exact (le_trans (hom_operator_norm_bound hB hB basis L0 v) (ler_wpM2r vn l0)).
have diff : L0 v - v = (L0-idV) v.
  by rewrite (linB (hom_eval_linear _)) /idV hom_of_linearE.
rewrite diff.
apply: (le_trans (hom_operator_norm_bound hB hB basis _ _)).
apply: (ler_wpM2r vn).
rewrite -mulrA.
exact (le_trans err (ler_wpM2l (ler0n R 2) op)).
Qed.

(** Source for [aer_normal_nearest_kernel]: blueprint lt:new-nearest.
    The differential vanishes on the normal space. *)
Lemma aer_normal_nearest_kernel (x : V) :
  U x -> forall w, tau (p x) w = 0 -> P0 x w = 0.
Proof.
move=> ux w zero.
have le := (@aer_normal_nearest_bounds x ux w).1.
rewrite zero inner_norm0 mulr0 in le.
by apply/eqP; rewrite -(inner_norm_eq0 hB) eq_le le inner_norm_nonnegative.
Qed.
End NormalNearest.
