(** OpenAI (2026), Lemma 7.2. Comparison of adjacent height estimates. *)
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
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP MeasureAlmostBasic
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl MeanHeightBound MeanHeightSup IntegralCauchy FailureHeightDisk FailureHeightBound FailureHeightPrice.
From OpenAI2026aer Require Import RadialWeights FailureHeightFunction
  FailureRadialAdjacent FailureRadialPrices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


(** Source for [aer_failure_radial_endpoint_bounds]: blueprint
    eq:ce:limitfrequency. Compare the cutoff radii to those
    of the two unweighted height integrals. *)
Lemma aer_failure_radial_endpoint_bounds (R : realType) (rho ell : R) :
    0 < rho -> 8*rho <= 1 -> 0 < ell ->
    [ /\ 0 < rho/1024, 0 < 8*rho <= 1,
      0 < rho/1024*ell, 0 < 8*rho*ell &
      rho/1024*ell <= rho*ell ].
Proof.
move=> dp high ep.
have lo := divr_gt0 dp (ltr0n R 1024).
have top := mulr_gt0 (ltr0n R 8) dp.
split.
- exact lo.
- exact (introT andP (conj top high)).
- exact (mulr_gt0 lo ep).
- exact (mulr_gt0 top ep).
apply: (ler_wpM2r (ltW ep)).
rewrite ler_pdivrMr; last exact (ltr0n R 1024).
exact (ler_peMr (ltW dp) (ler1n R 1024)).
Qed.

Section FailureRadialEndpointScale.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variable S : set X.
Variables (c w : X) (rho ell : R).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation foot := (fun z : L => P (pos z)).
Local Notation t := (fun z : L => (N (foot z-c))^+2).
Local Notation len := (fun z : L => N (pos z-foot z)).
Local Notation disk := (fun x => foot @^-1` @metric_closed_ball R X x (rho*ell)).
Local Notation raw := (fun x (I : R) =>
  [ /\ 0 <= I, measure_measurable V (disk x) &
    is_measure_integral (measure_restrict V (disk x))
      (real_total_integrand (fun z => (len z)^+2)) (I*ell^+m)%:E ]).
Local Notation H r A :=
  (is_measure_integral V (real_total_integrand
    (fun z => 1*aer_psi 4 r (t z)*(len z)^+2)) A%:E).
Local Notation a := (rho/1024*ell).
Local Notation b := (8*rho*ell).
Local Notation cost := (2+8/(rho/1024)^+m).

(** Source for [aer_failure_radial_endpoint_scale]: blueprint
    eq:ce:limitfrequency. The unweighted integrals are taken
    over balls of equal radii. Apply each comparison on its
    own integration domain. *)
Lemma aer_failure_radial_endpoint_scale (I J A B : R) :
  0 < rho -> 8*rho <= 1 -> 0 < ell -> allard_local_varifold V ->
  mdist c w <= 2*(rho*ell) -> raw w I -> raw c J -> H a A -> H b B ->
  I <= cost * ((b^+m)^-1*B) /\ (a^+m)^-1*A <= cost * J.
Proof.
move=> dp high ep var up [xn mx ix] [zn mz iz] hi hj.
destruct (@aer_failure_radial_endpoint_bounds R rho ell dp high ep)
  as [lo top ap bp sub].
have room : mdist c w+rho*ell <= 3*b/4.
  rewrite -[8*rho*ell]mulrA.
  exact (aer_failure_radial_room (mulr_gt0 dp ep) up).
refine (@aer_failure_radial_homothety R m (rho/1024) (8*rho)
  ell I J A B lo top ep xn zn _ _).
- exact (@aer_failure_radial_shift R n m U V S c var b bp w
    (rho*ell) (I*ell^+m) B room mx ix hj).
exact (@aer_failure_radial_enlarge R n m U V S c var a ap
  (rho*ell) (J*ell^+m) A sub mz iz hi).
Qed.
End FailureRadialEndpointScale.

Section FailureRadialEndpoints.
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
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation core t := (cb m y (t* ell)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation foot := (fun z : bundle => p0 (pos z)).
Local Notation len := (fun z : bundle => N n (pos z-foot z)).
Local Notation base z u := (cb n (g z) u).
Local Notation crowd z u := (foot @^-1` base z u).
Variables (Z : X m -> R) (x z : X m).
(** Source for [aer_failure_radial_graph_distance]: blueprint
    eq:ce:limitfrequency. Compare the distance of the two graph
    points to that of their horizontal projections. *)
Lemma aer_failure_radial_graph_distance (rho : R) :
  0 < ell -> @aer_failure_graph_control R m l p q f y ell ->
  core 66 x -> core 66 z -> mdist x z <= rho*ell ->
  mdist (g z : X n) (g x) <= 2*(rho*ell).
Proof.
move=> ep ctrl cx cz close.
change (is_true (mdist y x <= 66*ell)) in cx.
change (is_true (mdist y z <= 66*ell)) in cz.
have big : 66*ell < 80*ell by rewrite ltr_pM2r // ltr_nat.
have ax : disk 80 x := le_lt_trans cx big.
have az : disk 80 z := le_lt_trans cz big.
have up := (andP (@aer_failure_graph_distances R m l p q f y ell ctrl x z ax az)).2.
rewrite metric_sym inner_metric_distanceE.
rewrite inner_metric_distanceE in close.
exact (le_trans up (ler_wpM2l (ler0n R 2) close)).
Qed.

Section RelativeHeight.
Variable rho : R.
Hypotheses (dp : 0 < rho) (high : 8*rho <= 1).
Local Notation a := (rho/1024* ell).
Local Notation b := (8*rho* ell).
Local Notation c := (g z : X n).
Local Notation t := (fun u : bundle => (N n (foot u-c))^+2).
Local Notation H r A :=
  (is_measure_integral V0 (real_total_integrand
    (fun u => 1*aer_psi 4 r (t u)*(len u)^+2)) A%:E).
Local Notation cost := (2+8/(rho/1024)^+m).

(** Source for [aer_failure_radial_comparison]: blueprint eq:ce:limitfrequency.
    The large disc about the second centre contains the first
    disc in the region on which the height kernel is bounded below.
    At the small radius the kernel vanishes outside the second disc. *)
Theorem aer_failure_radial_comparison (A B : R) :
  0 < ell -> @aer_failure_graph_control R m l p q f y ell ->
  allard_local_varifold V0 ->
  @aer_failure_height_function R m l p q f y ell U V rho Z ->
  core 66 x -> core 66 z -> mdist x z <= rho* ell ->
  H a A -> H b B ->
  Z x <= cost * ((b^+m)^-1*B) /\ (a^+m)^-1*A <= cost * Z z.
Proof.
move=> ep ctrl var height cx cz close hi hj.
exact (@aer_failure_radial_endpoint_scale R n m U0 V0 S0 c (g x)
  rho ell (Z x) (Z z) A B dp high ep var
  (@aer_failure_radial_graph_distance rho ep ctrl cx cz close)
  (height x cx) (height z cz) hi hj).
Qed.
End RelativeHeight.
Local Notation rho := (1/4096:R).
Local Notation a := (rho/1024* ell).
Local Notation b := (8*rho* ell).
Local Notation c := (g z : X n).
Local Notation t := (fun u : bundle => (N n (foot u-c))^+2).
Local Notation H r A :=
  (is_measure_integral V0 (real_total_integrand
    (fun u => 1*aer_psi 4 r (t u)*(len u)^+2)) A%:E).
Local Notation cost := (@aer_failure_radial_constant R m).

(** Source for [aer_failure_radial_endpoints]: blueprint eq:ce:limitfrequency.
    The large disc about the second centre contains the first
    disc in the region on which the height kernel is bounded below.
    At the small radius the kernel vanishes outside the second disc. *)
Theorem aer_failure_radial_endpoints (A B : R) :
  0 < ell -> @aer_failure_graph_control R m l p q f y ell ->
  allard_local_varifold V0 ->
  @aer_failure_height_function R m l p q f y ell U V rho Z ->
  core 66 x -> core 66 z -> mdist x z <= rho* ell ->
  H a A -> H b B ->
  Z x <= cost * ((b^+m)^-1*B) /\ (a^+m)^-1*A <= cost * Z z.
Proof.
destruct (@aer_failure_radial_relatives R) as [dp high].
exact (@aer_failure_radial_comparison rho dp high A B).
Qed.
End FailureRadialEndpoints.
