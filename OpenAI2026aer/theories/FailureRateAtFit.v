(** OpenAI (2026), Lemma 7.2. Pass from a failed fit to the separated pairs in Lemma 7.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MeasureBasic
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart FailureCountIdentify FailureCountChoice FailureCountGrowth FailureBaseCount FailureWindowFit FailureGraphControl SelectionMeasure FailureChargeBound FailureCountDefect TotalVariation FailureCountControl FailureChargeConstants InwardCutCost InwardCutoffProfile FailureHeightMass FailureTotalMass FailureCutRates FailureChargeComparison FailureHeightFunction FailureHeightNormal MeanHeightBound FailureChargeLengths FailureChargeOuter FailureChargeInner FailureHeightStart FailureChargePair FailureChartFacts FailureRateConstants FailureRateTransfer FailureRadialLengths FailureRateConclusion FailureRatePlan FailureRateLimits FailureChartRestriction FailureSplitGoal FailurePairs FailureGraphTilt FailureWindowSize.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRateAtFit.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation vert := (fun z : X n => (q (z-0) : X l)).
Local Notation gap := (fun z : X n => N l (vert z-f (hor z))).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation pn := (@federer1959_nearest_point R n (closure S)).
Local Notation p0 := (@federer1959_nearest_point R n (closure S0)).
Local Notation W := (hor @^-1` disk 72).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation U0 := (U1 `&` (pn @^-1` W)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation patch := (@aer_failure_graph_patch R m l p q f y ell).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation V0 := (@allard_local_open_restrict R n m U U0 V).
Local Notation mu0 := (@local_varifold_weight R n m U0 V0).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).

Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Variables (Q d j0 h0 : nat) (C0 C t0 A eps a a0 b0 h s : R).
Local Notation kappa := (1/(4* j0%:R)).
Local Notation r := (512* s).
Local Notation M0 := (s^+d).
Local Notation b := (M0*(ell/s)^+j0.-1).
Local Notation D := (C0* s).
Local Notation top := (C0* b).
Local Notation chart := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation win := (@aer_failure_window_fit R m l p q f y ell U V r top).
Local Notation plan := (@aer_failure_rate_plan R m l p q Q j0 k C0 C t0 A eps a).
Local Notation separate := (@aer_failure_split R m l T p q frame Q d j0 h0 C0 k
  kappa C t0 A eps a0 b0 h).
Local Notation signed := (@aer_contact_signed_interior R n m true 4 Q k kappa C t0).
Local Notation fit := (@aer_fit_patch_data R m l T p q 0 U V Q frame r s ell M0 C0 j0 d h0 y f).
Local Notation fail := (exists x, [ /\ measure_support mu x, cyl r x,
  disk 64 (hor x) & b* ell < gap x ]).

(** Source for [aer_failure_rate_at_fit]: blueprint ce:failed,
    eq:ce:physicalparameters and eq:ce:charge. Apply the estimate
    for the signed excess on the restricted tube. Transfer the
    height bound to the required centre and separate the sheets
    with the original horizontal projection. *)
Theorem aer_failure_rate_at_fit :
    (0 < m)%N -> (4 <= d < j0)%N -> 0 < C0 -> 1 <= k -> 1 <= A -> 0 < eps ->
    plan -> separate -> signed ->
    open U -> is_local_integral_varifold V -> variation U = 0%E ->
    0 < ell <= s -> s <= a -> s <= a0 -> N m y <= s ->
    @aer_failure_bounds R m l p q U V Q r -> fit -> patch d k -> chart -> fail ->
    forall z, N m (y-z) < 30* ell ->
      @aer_failure_pairs R m l T p q 0 U V Q j0 r 1 b0 h 64 z ell.
Proof.
move=> mp /andP[d4 dj] cp kp a1 epsp plan0 split0 sign ou integral stationary
  es sa sa0 yy start ft geom ch bad z near.
have [A0 [B0 [t [w [dw [M [v0 [v1 [e [u [u1 [L [bn profile select make
    [c1 c2 budget law0 limits]]]]]]]]]]]]]] := plan0.
have [one tiny room tilt [scale small dv dv1 [eu le terms]]] := @limits s ell es sa.
have dd := leq_trans (leqnSn 3) d4.
have range := introT andP (conj dd dj).
have [bm ms lb hb] := @aer_failure_window_size_bounds R ell d j0 s C0
  range es one cp small.
have [win0 jf mf] := @aer_failure_window_size_data R m l T p q frame f y ell U V
  Q d j0 h0 s C0 range es one yy cp small start ft.
have /andP[ep es0] := es.
have /andP[bp bm0] := bm.
have sp := lt_le_trans ep es0.
have dp := mulr_gt0 cp sp.
have d1 : D <= 1 by apply: le_trans small _; rewrite div1r invf_le1 ?ler1n ?ltr0n.
have d8 : D <= 1/8 by apply: le_trans small _; rewrite !div1r lef_pV2 ?posrE ?ltr0n // ler_nat.
have ctrl := @aer_failure_graph_control_make R m l T p q frame f y ell
  d D dd (introT andP (conj (ltW dp) small)) jf mf.
have turn := @aer_failure_graph_tilt R m l T p q frame f y ell k D d geom ep dd
  (introT andP (conj (ltW dp) d8)) tilt jf mf.
have hn := ltW (andP hb).1.
have hh : 0 <= top <= 1/2 by rewrite hn; have := (andP hb).2; lra.
have hd := ler_wpM2l (ltW cp) (le_trans bm0 ms).
have db := ler_wpM2l (ltW cp) ms.
have [be hu ha close thin] := @terms b (introT andP (conj bp (le_trans bm0 ms))).
have [DM [DC bounds]] := make f y ell P0 G0
  (introT andP (conj ep (le_trans es0 one))) room ch.
have [tube [Xi [P [sigma facts]]]] := @aer_failure_chart_restriction R m l T p q frame
  f y ell U V P0 G0 k Q d kappa C t0 r top ep d4 (introT andP (conj hn (andP hb).2))
  integral stationary geom ch win0 sign.
have [full _ _ test _] := ft.
have ay : disk 80 y by rewrite /metric_open_ball /= mdistxx mulr_gt0 ?ltr0n.
have fy : N l (f y) <= s.
  apply: le_trans (aer_glued_jet_value full ay) _.
  exact (ler_piMl (ltW sp) (le_trans db d1)).
have [pay [I0 [measure height]]] := @aer_failure_rate_conclusion R m l T p q frame
  f y ell U V P0 G0 k A0 DM DC tube Xi P B0 t Q d s top D (C0* M0) M w dw
  ep es0 yy fy ctrl integral start geom win0 test dp hh hd db dd jf mf thin tiny
  profile bounds select bn sigma C0 b A v0 v1 mp bp erefl c1 c2 dv dv1 budget close
  scale j0 C t0 eps e u u1 L facts kp a1 epsp law0 d1 le be lb eu hu ha bad z near.
exact (@split0 U V ou integral stationary s ell y f es sa0 yy start ft bm ms lb
  small jf geom turn win0 ctrl P0 G0 tube Xi P sigma facts z near pay I0 measure height).
Qed.
End FailureRateAtFit.
