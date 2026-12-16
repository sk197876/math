(** OpenAI (2026), Lemma 7.2. Separation on a set of fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitGoal.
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

Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation bundle U := (@metric_subset R GB (pi @^-1` U)).
Local Notation variation U V := (@allard_local_total_first_variation R n m U V).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

(** Source for [aer_failure_split]: blueprint ce:failed,
    eq:ce:physicalparameters and eq:ce:charge. Measure the
    second moment on the restricted bundle and count the
    separated fibres in the original horizontal plane. *)
Definition aer_failure_split (Q d e h0 : nat) (C0 k kappa C t0 A v u b0 h : R) :=
  forall (U : set (X n)) (V : set (bundle U) -> \bar R),
    open U -> is_local_integral_varifold V -> variation U V U = 0%E ->
    forall (s ell : R) (y : X m) (f : E m -> E l),
    0 < ell <= s -> s <= u -> N m y <= s ->
    let r := 512* s in
    let M := s^+d in
    let b := M*(ell/s)^+e.-1 in
    let disk := fun t => @metric_open_ball R (X m) y (t* ell) in
    let g := @aer_glued_graph R m l p q 0 f in
    let S := (g @` disk 79 : set (X n)) in
    let S0 := (g @` disk 72 : set (X n)) in
    let pn := @federer1959_nearest_point R n (closure S) in
    let p0 := @federer1959_nearest_point R n (closure S0) in
    let U1 := @aer_failure_window R m l p q y (f y) (76* ell) (ell/2) in
    let U0 := U1 `&` (pn @^-1` (hor @^-1` disk 72)) in
    let V0 := @allard_local_open_restrict R n m U U0 V in
    let pos := fun z : bundle U0 => pi (set_val z) in
    let foot := fun z => p0 (pos z) in
    let proj := fun a : bundle U0 -> R =>
      measure_pushforward foot (measure_with_density V0 (real_total_integrand a)) in
    @aer_failure_bounds R m l p q U V Q r ->
    @aer_fit_patch_data R m l T p q 0 U V Q frame r s ell M C0 e d h0 y f ->
    0 < b <= M -> M <= s -> ell^+e <= b -> C0* s <= 1/1024 ->
    jet (disk 80) f d 1 (C0* s) ->
    forall geom : @aer_failure_graph_patch R m l p q f y ell d k,
    let big := aer_failure_patch_nearest geom in
    (forall x, forall dx : U1 x,
      aer_tilt T (aer_tangent_plane (aer_tube_manifold big)
        (aer_tube_range big dx)) <= 1/32) ->
    @aer_failure_window_fit R m l p q f y ell U V r (C0* b) ->
    @aer_failure_graph_control R m l p q f y ell ->
    forall (P0 G0 : Hom (E m) (E m)) (tube : @aer_nearest_tube R n m S0 U0 k)
      (Xi : E n -> J) (P : E n -> H) (sigma : set (X m) -> \bar R),
    @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0
      (C0* b) tube Xi P sigma ->
    forall w : X m, N m (y-w) < 30* ell ->
    let T0 := @aer_inward_affine R (E m) y P0 in
    let T1 := @aer_inward_inverse R (E m) y G0 in
    let psi := fun x : X m => g (T0 x) in
    let cell := cb m (T1 w) (ell/8) in
    let D := proj (aer_tube_tilt tube) in
    let Lambda := proj (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true) in
    (sigma cell + (D (psi @` cell) + Lambda (psi @` cell)) <= (A*b^+2*ell^+m)%:E)%E ->
    forall I, is_measure_integral
      (measure_restrict V0 (foot @^-1` cb n (g w) (ell/4096)))
      (real_total_integrand (fun z => (N n (pos z-foot z))^+2)) I%:E ->
    v*b^+2*ell^+2*ell^+m <= I ->
    @aer_failure_pairs R m l T p q 0 U V Q e r 1 b0 h 64 w ell.
End FailureSplitGoal.
