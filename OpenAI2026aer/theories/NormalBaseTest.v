(** OpenAI (2026), Lemma 2.10. The scalar base test composed
    with the nearest point projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormMetric EuclideanClosedSupportTubeNorm NormRegularityLocal NormDifferentialLinear ProductInnerDifferential NormBoundedLinearTopology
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

Section NormalBaseTest.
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

Variables (f : T -> R) (Df : T -> Hom T R^o).
Hypotheses (df : is_norm_class_one_field NT abs setT f Df)
  (off : forall y, ~ K y -> f y = 0).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation scalar := (fun x : V => back f (p x)).
Local Notation patchU := (fun x : V => U x /\ W (p x)).
Local Notation outU := (fun x : V => U x /\ ~ patch (p x)).

(** Source for [aer_normal_patch_open]: blueprint eq:lt:height-normal.
    The two open sets cover the tube. On one use the inverse chart,
    and on the other use the zero function. *)
Lemma aer_normal_patch_open :
  [ /\ forall x, U x -> patchU x \/ outU x,
    forall x, patchU x -> norm_domain_interior N patchU x &
    forall x, outU x -> norm_domain_interior N outU x ].
Proof.
have nearest := (aer_nearest_class_one tube).1.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have op : @open (real_norm_metric_space GN) (~` patch).
  exact: (closed_openC (compact_closed (@metric_hausdorff R _)
    ((inner_norm_compact_topology_iff hB patch).1 (aer_gaussian_patch geo).1))).
have ct := @norm_class_constant R V R^o N abs GN GA (~` patch) 0 1
  (fun x ox => (norm_domain_interior_neighbourhood GN _ x).2 (op x ox)).
split.
- move=> x ux; case: (pselect (patch (p x)))=> px; last by right.
  left; split=> //.
  have [y ky eqn] := px.
  by rewrite -eqn; exact (norm_coordinate_backward_membership chart (ka ky)).2.
- exact (fun x wx => (norm_class_continuous (norm_class_composition nearest cf) wx).1).
exact (fun x nx => (norm_class_continuous (norm_class_composition nearest ct) nx).1).
Qed.

(** Source for [aer_normal_base_class]: blueprint eq:lt:height-normal.
    No regularity of the boundary of the compact patch is needed. *)
Lemma aer_normal_base_class : norm_class GN GA U scalar 1%N.
Proof.
have [cover pin out] := aer_normal_patch_open.
have cf := (@norm_class_firstP R T R^o NT abs GT GA setT f).2 (ex_intro _ _ df).
have ch := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have test := @norm_class_compose_on R V T R^o N NT abs GN GT GA W setT
  phi f 1 (fun _ _ => I) ch cf.
apply: norm_class_local_representatives=> x ux.
case: (cover _ ux)=> [wx|nx].
- exists patchU,(fun q => f (phi (p q))); split=> //.
  split; first by move=> y [uy _].
  split; first exact (norm_class_composition (aer_nearest_class_one tube).1 test).
  move=> y [uy wy]; exact (esym (aer_patch_lift_on chart off (aer_tube_range tube uy) wy)).
exists outU,(fun _ => 0); split=> //.
split; first by move=> y [uy _].
split; first exact (@norm_class_constant R V R^o N abs GN GA outU 0 1 out).
move=> y [_ ny]; exact (esym (aer_chart_lift_off _ _ ny)).
Qed.

(** Source for [aer_normal_base_differential]: blueprint eq:lt:height-normal.
    The scalar differential is zero off the compact patch. *)
Theorem aer_normal_base_differential :
  exists D : V -> Hom V R^o, [ /\ is_norm_class_one_field N abs U scalar D,
    forall q, U q -> patch (p q) -> forall w,
      D q w = Df (phi (p q)) (C (p q) (P0 q w)) &
    forall q, U q -> ~ patch (p q) -> D q = 0 ].
Proof.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have [cover pin out] := aer_normal_patch_open.
have [D field] := (@norm_class_firstP R V R^o N abs GN GA U scalar).1 aer_normal_base_class.
exists D; split=> // q uq pq.
- have wq : W (p q).
    have [y ky eqn] := pq.
    by rewrite -eqn; exact (norm_coordinate_backward_membership chart (ka ky)).2.
  have ii := pin q (conj uq wq).
  have into x (hx : patchU x) := hx.1.
  have ds := norm_differential_restrict into ii (norm_class_one_differential field uq).
  have dn := norm_differential_restrict into ii (norm_class_one_differential dp uq).
  have dc := @norm_differential_compose_on R V V T N N NT GN GN GT patchU W p phi q _ _
    (fun x hx => hx.2) dn (aer_gaussian_inverse geo wq).
  have comp := @norm_differential_compose_on R V T R^o N NT abs GN GT GA patchU setT
    (fun x => phi (p x)) f q _ _ (fun _ _ => I) dc (norm_class_one_differential df I).
  have agree x (hx : patchU x) : scalar x = f (phi (p x)).
    exact (aer_patch_lift_on chart off (aer_tube_range tube hx.1) hx.2).
  by move=> w; rewrite (norm_differential_unique GN GA
    (norm_differential_domain_agreement GN agree ds) comp) !hom_compE.
have ii := out q (conj uq pq).
have ds := norm_differential_restrict (fun x (hx : outU x) => hx.1) ii
  (norm_class_one_differential field uq).
have agree x (hx : outU x) : scalar x = 0 := aer_chart_lift_off _ _ hx.2.
exact (norm_differential_unique GN GA
  (norm_differential_domain_agreement GN agree ds)
  (@norm_differential_constant R V R^o N abs GN GA outU q 0 ii)).
Qed.
End NormalBaseTest.
