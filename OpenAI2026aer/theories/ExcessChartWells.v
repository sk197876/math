(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    The two stationarity inequalities at a fixed collection
    of distinct wells. *)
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
  HeightAction ContactAction HeightGaussianAction HeightGaussianMoving ExcessWells
  ExcessWellsField ExcessWellsRate ExcessWellsContinuous
  ExcessChartMoment ExcessChartMixed ExcessMultiplier ExcessWellBody
  ExcessChartTail ExcessChartBalance ExcessIntegralError NormalCurvedTest NormalErrorFactor.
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



Section ExcessChartWells.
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
Local Notation XZ := (inner_metric_space hZ).
Local Notation z0p := (fun z : L => (val z : XZ)).
Local Notation act := (@aer_height_action R [the topologicalType of L]
  [the topologicalType of XZ] V0).
Local Notation A0 := (fun s : R => act (pull (Gf s)) z0p).
Local Notation B0 := (fun s : R => act (pull (Jf s)) z0p).
Local Notation domain := (XZ * line)%type.
Local Notation cont := (fun h : domain -> line =>
  forall p : domain, 0 < p.2 -> h @ p --> h p).
Variable wells : seq Z0.
Variables a s : R.
Local Notation mg := (fun p : domain => (@aer_excess_moment R j p.2 wells p.1 : line)).
Local Notation mr := (fun p : domain => (@aer_excess_moment_rate R j p.2 wells p.1 : line)).
Local Notation G0 t := (@aer_excess_moment R j t wells).
Local Notation V1 t := (@aer_excess_moment_rate R j t wells).
Local Notation g t := (pull (Gf t)).
Local Notation rate z := (pull (Jf s) z*G0 s (val z) + g s z*(s*V1 s (val z))).
Local Notation vec := (@aer_excess_vector R j s wells).
Local Notation len := (fun y : Z0 => NZ (vec (l^-1 *: y))/s).
Local Notation sq := (fun y : XZ => (NZ (vec y)/s)^+2).
Local Notation M0 := (fun y : X => len (height y)).
Local Notation test := (fun y : X => back (Gf s) (p y)).
Hypotheses (uq : uniq wells) (an : 0 <= a) (sp : 0 < s).

Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV).
Hypothesis di : is_norm_class_one_field N oz W0 I0 DI0.
Hypothesis frame : aer_normal_frame S W K psi curved Z C0 I0 DI0.
Hypothesis mn : (m <= n)%N.
Local Notation u := (aer_gaussian_direction x s).
Local Notation w0 z := (E (point z) (u (point z))).
Local Notation vv z := (vec (val z)).
Local Notation qq z := (Z (base z) (Q z (w0 z))).
Local Notation dist z := (N (disp (pos z))).
Local Notation c := (@aer_variation_constant R m k).
Local Notation j0 := (@aer_normal_constant R m n C0 k).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp z := (Id-P (Q0 z)).
Local Notation good z := (U (pos z) /\ measure_support weight (pos z)).
Local Notation rad z := (aer_radial_defect (plane z) (w0 z)).
Local Notation curve := (fun t => a*A0 t (G0 t)).
Local Notation F1 := (fun z : L => a*(g s z*BZ (vv z) (qq z)/s)).
Local Notation bulk := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Variables (tr0 : L -> R) (q : nat) (B1 d1 e H1 t : R).
Local Notation c1 := (10*q%:R*(4*e^+2)).
Local Notation high := (@aer_excess_outer_weight R m x t s f).
Local Notation near0 z := (@aer_excess_near_well R j s wells e (val z)).
Local Notation times y := (s^+2*(a*y)).
Hypotheses (s1 : s <= 1) (tp : 0 <= t) (ts : t*s <= h)
  (far : forall y, 5 < mdist x y -> f y = 0)
  (flat : curved = false -> d = 0)
  (bn : 0 <= B1) (b1 : B1 <= 1)
  (budget : curved = true -> forall r, 0 <= r <= H1 ->
    [ /\ 0 <= d <= B1, c*(l+r) <= B1, 8*C0 * l <= B1,
      4*d+2*k*r <= B1 & j0 * l <= B1 ])
  (projection : forall z : L, patch (base z) -> forall w,
    I0 (base z) (Z (base z) w) = perp z w)
  (tn : forall z, 0 <= tr0 z)
  (dn : 0 <= d1) (size0 : (size wells <= q)%N) (small0 : e <= 1/2)
  (small : forall z, good z -> patch (base z) -> dist z <= H1)
  (body : forall z, good z -> patch (base z) -> mdist x (point z) <= t*s ->
    G0 s (val z) <= d1*s^+2)
  (close0 : forall z, good z -> patch (base z) -> mdist x (point z) <= t*s ->
    near0 z \/ tr0 z = tilt z).
Variables (tilt0 tr1 rad0 E0 G1 Y1 T1 : R).
Local Notation price := (@aer_excess_height_error R m n B1 d1 c1 (curve s)
  (times E0) (times tilt0) (times G1) (times Y1) (times T1)).
Local Notation cost := (10*times tr1+price).

(** Source for [aer_excess_chart_wells]: blueprint
    eq:ex:moment-derivative, eq:ex:radial-bound and
    eq:pk:flux-lower. The test coefficient is differentiated
    with the wells held fixed. *)
Theorem aer_excess_chart_wells :
    int (fun z => g s z*tilt z) tilt0 ->
    int (fun z => g s z*tr0 z) tr1 ->
    int (fun z => g s z*rad z) rad0 ->
    int (fun z => pull bulk z*en z) E0 -> int (pull high) G1 ->
    int (fun z => pull tail z*en z) Y1 -> int (pull tail) T1 ->
    exists dU flux, [ /\ D curve s (dU/s), int F1 flux,
      dU <= 2*times tilt0+cost,
      2*times tilt0 <= 2*s^+2*flux+cost &
      forall w, 4*w*s^+2*flux <= times rad0+4*w^+2*curve s ].
Proof.
move=> it ih ir ie ig iy i0.
destruct (@aer_excess_moving_derivative R m n S W A K phi psi C M E F l d geo
  k U tube Xi D0 curved V0 P0 setting j W0 Z DZ C0 sw dz gauge x h f eta df cut
  wells a s uq sp) as [iu [dU [iv du]]].
destruct (@aer_excess_flux_integral R m n S W A K phi psi C M E F l d geo
  k U tube Xi D0 curved V0 P0 setting j W0 Z DZ C0 sw dz gauge x h f eta df cut
  wells a s uq sp) as [flux im].
have ip := @aer_excess_integral_error R m n B1 d1 c1 L V0
  setting.2.2.2.2.2.1.1.1 s a (g s) (fun z => G0 s (val z)) tilt en
  (pull bulk) (pull tail) (pull high) _ _ _ _ _ _ iu ie it ig iy i0.
destruct (@aer_excess_multiplier_exists R j s wells sp uq) as [DG [Hess smooth]].
have bound := @aer_excess_well_test R j s wells DG Hess sp s1 uq smooth.
have first w := @aer_excess_multiplier_bounds R j s wells sp uq DG Hess smooth w.
have der0 w : forall u, NZ (Hess w u-2 *: u) <= 10*NZ u.
  by have [_ _ _ _ last] := first w.
have err := @aer_excess_well_quadratic R j s wells DG Hess e q sp uq smooth.
have vel w := @aer_excess_moment_rate_value R j wells w s sp.
have cn := mulr_ge0 (mulr_ge0 (ler0n R 10) (ler0n R q))
  (mulr_ge0 (ler0n R 4) (sqr_ge0 e)).
have rn := @aer_excess_outer_positive R m x t s h K f eta df sp cut.
have edge := @aer_excess_outer_tail R m x t s h K f eta df tp sp cut.
have body0 z (hz : good z) (pz : patch (base z)) :
    G0 s (val z) <= d1*s^+2 \/ bulk (point z) <= high (point z).
  case: (leP (mdist x (point z)) (t*s))=> dist0.
  - by left; exact (@body z hz pz dist0).
  by right; exact (edge _ (ltW dist0)).
have close z (hz : good z) (pz : patch (base z)) :
    (forall w, NZ (Hess (val z) w-2 *: w) <= 2*c1*NZ w) \/
      tr0 z = tilt z \/ bulk (point z) <= high (point z).
  case: (leP (mdist x (point z)) (t*s))=> dist0; last first.
    by right; right; exact (edge _ (ltW dist0)).
  case: (@close0 z hz pz dist0)=> h0; last by right; left.
  left; exact (err _ size0 small0 h0).
destruct (@aer_excess_chart_balance R m n S W A K phi psi C M E F l d geo
  k U tube Xi D0 curved V0 P0 setting j W0 Z DZ C0 sw dz gauge x h f eta df cut
  (G0 s) DG (aer_excess_multiplier_smooth smooth) I0 DI0 di
  (fun w => 2 *: vec w) Hess (aer_excess_multiplier_regular smooth)
  (aer_excess_multiplier_gradient smooth) s frame mn vec sp s1 (fun _ => erefl)
  bound tr0 high (V1 s) B1 d1 c1 dn cn projection der0 vel H1 a far flat bn b1
  budget an tn rn small body0 close _ _ _ _ _ _ _ iu iv it ih ir im ip)
  as [moment flux0 radial].
by exists dU,flux; split.
Qed.
End ExcessChartWells.
