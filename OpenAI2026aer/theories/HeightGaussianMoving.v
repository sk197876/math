(** OpenAI (2026), Lemma 2.10. The logarithmic derivative
    for a family of height multipliers. *)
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
  HeightGaussianCombination HeightGaussianIdentity MovingAction MovingActionRadius
  HeightAction ContactAction HeightGaussianAction.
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


Section HeightGaussianMoving.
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
Local Notation height0 := (fun z : L => (val z : XZ)).
Local Notation J0 := (@aer_height_action R [the topologicalType of L]
  [the topologicalType of XZ] V0).
Local Notation A0 := (fun s : R => J0 (pull (Gf s)) height0).
Local Notation B0 := (fun s : R => J0 (pull (Jf s)) height0).
Local Notation one := (fun _ : XZ => (1 : R)).
Local Notation area := ((U `&` measure_support weight) `&` (p @^-1` patch)).
Local Notation carrier := (height0 @` ((fun z : L => pos z) @^-1` area)).

Local Notation domain := (XZ * line)%type.
Local Notation cont := (fun h : domain -> line =>
  forall p : domain, 0 < p.2 -> h @ p --> h p).
Variables (a v : domain -> line).
Hypotheses (ca : cont a) (cv : cont v)
  (da : forall y u, 0 < u -> D (fun r => a (y,r)) u (v (y,u))).
Local Notation A1 u := (fun y : XZ => a (y,u)).
Local Notation V1 u := (fun y : XZ => v (y,u)).
Local Notation integral := (fun s : R => A0 s (A1 s)).
Local Notation time := (fun s : R => fun z : L => pull (Gf s) z * (s * v (val z,s))).

(** Source for [aer_height_gaussian_family_derivative]: blueprint
    eq:lt:height-gaussian. The second summand differentiates the
    multiplier at fixed scaled height. *)
Lemma aer_height_gaussian_family_derivative (s : R) : 0 < s ->
  D integral s (B0 s (A1 s)/s + A0 s (V1 s)).
Proof.
move=> sp.
have cc := aer_height_gaussian_carrier geo tube setting sw dz gauge.
apply: (@aer_moving_radius R [the topologicalType of XZ] s sp a v ca cv carrier cc
  (fun y u _ up => @da y u up) A0 (fun u b => B0 u b / u)
  (aer_height_gaussian_bound geo tube setting sw dz gauge cut)).
move=> b cb.
have [_ _ diff] := aer_height_gaussian_action geo tube setting sw dz gauge cut sp cb.
exact diff.
Qed.

(** Source for [aer_lemma_2_10_family]: OpenAI (2026), Lemma 2.10,
    blueprint eq:lt:height-gaussian, sentence about a varying
    multiplier. At the radius in question its spatial part is
    Gamma. The ordinary derivative v enters with a factor s. *)
Theorem aer_lemma_2_10_family (s c : R) :
  0 < s -> s <= 1 -> 0 <= c -> (forall y, a (y,s) = Gamma y) ->
  exists b j0 j1 e0 : R,
    [ /\ 0 <= b /\ int penalty b,
      forall r, 0 < r ->
        int (fun z => c * (pull (Gf r) z * a (val z,r))) (c * integral r),
      int (fun z => c * moment s z) j0,
      int (fun z => c * time s z) j1 &
      D (fun r => c * integral r) s ((j0+j1+e0)/s) /\ `|e0| <= factor s * (c*b) ].
Proof.
move=> sp s1 cp eqn.
have mm := setting.2.2.2.2.2.1.1.1.
have cf u (up : 0 < u) : continuous (A1 u) :=
  @aer_moving_fibre R [the topologicalType of XZ] u up a ca.
have cg : continuous (V1 s) :=
  @aer_moving_fibre R [the topologicalType of XZ] s sp v cv.
destruct (aer_height_transition_integral geo tube setting sw dz gauge cut dG der)
  as [b [bp ib]].
have [ii ij _] := aer_height_gaussian_action geo tube setting sw dz gauge cut sp (cf _ sp).
have rate0 : int (rate s) (B0 s (A1 s)).
  move: ij; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite eqn.
destruct (@aer_height_gaussian_rate R m n S W A K phi psi C M E F l d geo k U tube
  Xi D0 curved V0 P0 setting j W0 Z DZ C0 sw dz gauge x h f eta df cut Gamma DG dG I0
  DI0 di grad Hess der rep frame mn flat zero hn s _ _ sp s1 rate0 ib)
  as [y [iy le]].
exists b,(c*y),(c*(s*A0 s (V1 s))),(c*(B0 s (A1 s)-y)); split.
- exact (conj bp ib).
- move=> r rp.
  have [ir _ _] := aer_height_gaussian_action geo tube setting sw dz gauge cut rp (cf _ rp).
  exact (real_total_integral_scale mm c ir).
- exact (real_total_integral_scale mm c iy).
- apply: (real_total_integral_scale mm c).
  have [iv _ _] := aer_height_gaussian_action geo tube setting sw dz gauge cut sp cg.
  have i1 := real_total_integral_scale mm s iv.
  move: i1; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite mulrCA.
split.
- have diff := real_curve_derivative_scale c (aer_height_gaussian_family_derivative sp).
  have id0 (w u : R) :
      (c*y+c*(s*u)+c*(w-y))/s = c*(w/s+u).
    by field; rewrite (gt_eqF sp).
  rewrite id0; exact diff.
rewrite normrM (ger0_norm cp) mulrCA.
exact (ler_wpM2l cp le).
Qed.
End HeightGaussianMoving.
