(** OpenAI (2026), Lemma 2.10. The normal block in the orthonormal frame. *)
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
  WeightedLift ShapeBound TubeStationarity HeightGauge HeightFlux HeightVectorBounds NormalFrame NormalNearest
  NormalChartInverse NormalBaseTest NormalVectorField NormalVariation NormalFlatTest.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalBlockPairing.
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

Variables (f : T -> R) (Df : T -> Hom T R^o).
Hypotheses (df : is_norm_class_one_field NT abs setT f Df)
  (off : forall y, ~ K y -> f y = 0).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation scalar := (fun x : V => back f (p x)).
Local Notation patchU := (fun x : V => U x /\ W (p x)).
Local Notation outU := (fun x : V => U x /\ ~ patch (p x)).
Variables (v : Z0 -> Z0) (Dv : Z0 -> Hom Z0 Z0).
Hypothesis dv : is_norm_class_one_field NZ NZ setT v Dv.
Local Notation vec := (fun x : V => v (zeta x)).
Local Notation der := (fun x : V => Dv (zeta x)).
Local Notation turn := (fun x w : V => DZ (p x) (P0 x w) (disp x)).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j n)).
Local Notation field := (fun q : V => l *: I0 (p q) (vec q)).
Local Notation main := (fun q : V => hom_comp (I0 (p q)) (hom_comp (der q) (Z (p q)))).
Variables (grad : T -> T).
Hypothesis gradient : forall y w, Df y w = BT (grad y) w.
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation row z := (fun y : T => f y * IP (main (pos z)) (Q z) +
  BZ (vec (pos z)) (Z (base z) (Q z (E y (grad y))))).
Local Notation pointwise := (fun z : L => back (row z) (base z)).
Local Notation projected z := (Q z (I0 (base z) (vec (pos z)))).

Local Notation err0 z := (l *: C (base z) (P0 (pos z) (projected z))).
Local Notation main0 D z := (IP (D (pos z)) (Q z)).
Local Notation row0 D z := (fun y : T => f y * main0 D z + BT (grad y) (err0 z)).
Local Notation terms D := (fun z : L => back (row0 D z) (base z)).
Local Notation IPZ := (hom_inner hZ hZ (@coordinate_basisP R j)).
Local Notation hIPZ := (hom_inner_productP hZ hZ (@coordinate_basisP R j)).
Local Notation vv z := (hom_comp (Z (base z)) (hom_comp (Q z) (I0 (base z)))).
Local Notation normalrow z := (fun y : T => f y * IPZ (der (pos z)) (vv z) +
  BZ (vec (pos z)) (Z (base z) (Q z (E y (grad y))))).
Local Notation coordinates := (fun z : L => back (normalrow z) (base z)).

(** Source for [aer_normal_block_pairing]: blueprint eq:lt:height-normal.
    Move the two frame maps through the trace. The normal block
    is symmetric, even when the multiplier derivative is not. *)
Lemma aer_normal_block_pairing (z : L) (D : Hom Z0 Z0) :
  patch (base z) ->
  IP (hom_comp (I0 (base z)) (hom_comp D (Z (base z)))) (Q z) = IPZ D (vv z).
Proof.
move=> pz.
have adj := aer_normal_frame_adjoint frame pz.
have pr := projection_grassmannP (plane z).
have sym u w : BZ (vv z u) w = BZ u (vv z w).
  by rewrite !hom_compE (inner_symmetric hZ _ w) -!adj
    -(orthogonal_projector_symmetric pr) (inner_symmetric hB).
have comp : hom_comp (hom_comp (I0 (base z)) (hom_comp D (Z (base z)))) (Q z) =
    hom_comp (hom_comp (I0 (base z)) D) (hom_comp (Z (base z)) (Q z)).
  by apply: hom_ext=> x; rewrite !hom_compE.
have eqn : hom_comp (hom_comp (Z (base z)) (Q z)) (hom_comp (I0 (base z)) D) =
    hom_comp (vv z) D.
  by apply: hom_ext=> x; rewrite !hom_compE.
by rewrite (allard_2_3_5 pr _).2 comp aer_rectangular_trace eqn (inner_symmetric hIPZ)
  (aer_pairing_trace _ sym) !trace_HomE.
Qed.

(** Source for [aer_normal_height_terms]: blueprint eq:lt:height-normal.
    The two descriptions of the principal terms agree on the
    whole bundle after extension by zero. *)
Lemma aer_normal_height_terms : pointwise = coordinates.
Proof.
apply: funext=> z.
case: (pselect (patch (base z)))=> pz; last by rewrite !(aer_chart_lift_off _ _ pz).
by rewrite !(aer_chart_lift_on _ _ pz) (aer_normal_block_pairing _ pz).
Qed.

(** Source for [aer_lemma_2_10_normal_coordinates]: OpenAI (2026),
    Lemma 2.10, blueprint eq:lt:height-normal. The first contraction
    now takes place in the coordinate space of the normal frame. *)
Theorem aer_lemma_2_10_normal_coordinates :
  curved = false -> d = 0 -> int coordinates 0.
Proof.
rewrite -aer_normal_height_terms.
exact (aer_lemma_2_10_normal_flat geo tube setting sw dz frame gauge di df off dv gradient).
Qed.
End NormalBlockPairing.
