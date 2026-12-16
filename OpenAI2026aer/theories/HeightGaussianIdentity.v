(** OpenAI (2026), Lemma 2.10. The logarithmic derivative
    of the Gaussian integral with a fixed function of the height. *)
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
  FrameContinuity HeightHessian GaussianTransition GaussianTail
  HeightGaussianFlux HeightGaussianPairing GaussianHorizontalTail CutoffGradient
  HorizontalStationarity HorizontalHeightTest HorizontalHeight NormalFrame
  NormalNearest NormalChartInverse NormalBaseTest NormalVectorField NormalVariation
  NormalFlatTest HeightGaussianMoments HeightGaussianPatch HeightGaussianIntegral
  HeightGaussianCombination.
From Federer Require Import RealCurveDerivativeLaws RealCurveDerivativeAlgebra.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightGaussianIdentity.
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
Variables (Gamma : Z0 -> R) (DG : Z0 -> Hom Z0 R^o).
Hypothesis dG : is_norm_class_one_field NZ abs setT Gamma DG.
Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV).
Hypothesis di : is_norm_class_one_field N oz W0 I0 DI0.
Variables (grad : Z0 -> Z0) (Hess : Z0 -> Hom Z0 Z0).
Hypotheses (der : is_norm_class_one_field NZ NZ setT grad Hess)
  (rep : forall y v, DG y v = BZ (grad y) v).
Local Notation bm := (@coordinate_basisP R j).
Local Notation XZ := (inner_metric_space hZ).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation IZ := (inner_metric_space (hom_inner_productP hZ hB bm)).
Local Notation ZZ := (inner_metric_space (hom_inner_productP hZ hZ bm)).
Local Notation VZ := (inner_metric_space (hom_inner_productP hB hZ basis)).
Local Notation hess z :=
  (IP (hom_comp (I0 (base z)) (hom_comp (Hess (val z)) (Z (base z)))) (Q z)).
Local Notation u0 z := (Gamma (val z)).
Local Notation v0 z := (grad (val z)).
Local Notation u s := (aer_gaussian_direction x s).
Local Notation rad s z := (aer_radial_defect (plane z) (E (point z) (u s (point z)))).
Local Notation cost z := ((m%:R+tilt z) * `|u0 z| + NZ (v0 z)).
Local Notation penalty := (fun z : L => pull eta z * cost z).
Local Notation core s z := (u0 z*(rad s z-tilt z)+s^+2*hess z).
Local Notation moment s := (fun z : L => pull (Gf s) z * core s z).
Hypothesis frame : aer_normal_frame S W K psi curved Z C0 I0 DI0.
Hypotheses (mn : (m <= n)%N) (flat : curved = false) (zero : d = 0) (hn : 0 <= h).
Local Notation factor s := (@aer_gaussian_tail R m h s).
Local Notation mass s := (fun z : L => pull (Gf s) z * u0 z).
Local Notation rate s := (fun z : L => pull (Jf s) z * u0 z).

(** Source for [aer_height_gaussian_rate]: blueprint
    eq:lt:height-gaussian. The two test fields have the same cut-off.
    The integral which bounds their error is independent of the radius. *)
Lemma aer_height_gaussian_rate (s J0 B0 : R) :
  0 < s -> s <= 1 -> int (rate s) J0 -> int penalty B0 ->
  exists b : R, int (moment s) b /\ `|J0-b| <= factor s * B0.
Proof.
move=> sp s1 ij ib.
destruct (aer_height_gaussian_combination geo tube setting sw dz gauge cut dG di der
  s frame mn flat zero) as [Da [b [da bound ih iv]]].
destruct (aer_height_gaussian_moment geo tube setting sw dz gauge cut dG di der s)
  as [a ia].
exists a; split; first exact ia.
exact (@aer_height_gaussian_integral R m n S W A K phi psi C M E F l d geo
  k U tube Xi D0 curved V0 P0 setting j Z DZ C0 gauge x h f eta df cut
  Gamma DG I0 grad Hess rep s Da b sp s1 hn da bound J0 a B0 ij ih iv ia ib).
Qed.

(** Source for [aer_lemma_2_10_gaussian]: OpenAI (2026), Lemma 2.10,
    blueprint eq:lt:height-gaussian and eq:lt:chart-tail.
    The multiplier c permits either physical volume or volume
    divided by the m-th power of the chart scale. *)
Theorem aer_lemma_2_10_gaussian (c : R) : 0 <= c ->
  exists (I : R -> R) (B0 : R), 0 <= B0 /\
  forall s : R, 0 < s -> s <= 1 -> exists J0 e0 : R,
    [ /\ int (fun z => c * mass s z) (I s),
      int (fun z => c * moment s z) J0,
      D I s ((J0+e0)/s) & `|e0| <= factor s * B0 ].
Proof.
move=> cp.
have mm := setting.2.2.2.2.2.1.1.1.
destruct (aer_height_transition_integral geo tube setting sw dz gauge cut dG der)
  as [b [bp ib]].
destruct (aer_height_gaussian_derivative geo tube setting sw dz gauge cut dG)
  as [i [j0 law]].
exists (fun r => c*i r),(c*b); split; first exact (mulr_ge0 cp bp).
move=> s sp s1.
destruct (law s sp) as [ii [ij dj]].
destruct (aer_height_gaussian_rate sp s1 ij ib) as [a [ia le]].
exists (c*a),(c*(j0 s-a)); split.
- exact (real_total_integral_scale mm c ii).
- exact (real_total_integral_scale mm c ia).
- rewrite -mulrDr addrCA subrr addr0 -mulrA.
  exact (real_curve_derivative_scale c dj).
rewrite normrM (ger0_norm cp) mulrCA.
exact (ler_wpM2l cp le).
Qed.
End HeightGaussianIdentity.
