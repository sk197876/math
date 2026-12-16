(** OpenAI (2026), Lemma 7.2. The mass of the restricted bundle. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl MeanHeightBound MeanHeightSup IntegralCauchy FailureHeightMass FailureLocalMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureTotalMass.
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
Variables (k : R) (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation second z r B := (is_measure_integral (measure_restrict V0 (crowd z r))
  (real_total_integrand (fun v => (len v)^+2)) B%:E).
Local Notation bend := (aer_mean_height_coefficient m%:R k 0).
Local Notation price t M := (2*(1+M)/(omega* t^+m)).

Variables (Q : nat) (s H0 : R).
Local Notation cost := ((Q%:R+1)* omega*2^+m).
Local Notation vol := (cost*256^+m).

(** Source for [aer_failure_total_mass]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the same volume coefficient
    for the error in each test on the fitting disk. *)
Theorem aer_failure_total_mass :
    0 < ell -> ell <= s -> N m y <= s -> N l (f y) <= s ->
    @aer_failure_graph_control R m l p q f y ell ->
    is_local_integral_varifold V ->
    @aer_failure_bounds R m l p q U V Q (512* s) ->
    allard_local_varifold V0 -> 0 <= H0 <= ell ->
    (forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= H0) ->
    (V0 setT <= (vol* ell^+m)%:E)%E.
Proof.
move=> ep es yy fy ctrl integral start var /andP[hn small] height.
have at0 : core 72 y.
  by rewrite /metric_closed_ball /= inner_metric_distanceE subrr inner_norm0 mulr_ge0
    ?ler0n ?ltW.
have dy : disk 80 y.
  by rewrite /metric_open_ball /= inner_metric_distanceE subrr inner_norm0 mulr_gt0 ?ltr0n.
have inc : setT `<=` crowd y (144* ell).
  move=> v _.
  have hit : S0 (foot v) := aer_tube_range tube (set_valP v).
  rewrite /preimage /metric_closed_ball /= metric_sym inner_metric_distanceE.
  change (is_true (N n (foot v-g y) <= 144* ell)).
  move: hit=> [x hx eqn]; rewrite -eqn.
  have more : 72* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  have ax : disk 80 x := lt_trans hx more.
  have high := (andP (aer_failure_graph_distances ctrl ax dy)).2.
  move: hx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE=> hx.
  apply: le_trans high _.
  by apply: le_trans (ler_wpM2l (ler0n R 2) (ltW hx)) _; rewrite mulrA -natrM.
have cap := @aer_failure_height_mass R m l p q f y ell U V y (144* ell) H0 var height.
apply: (le_trans (measure_mono var.1 inc) (le_trans cap _)).
apply: (@aer_failure_local_bound R m l T p q frame f y ell U V Q s ep es yy fy ctrl integral
  start y (H0+144* ell) 256 at0).
- have pe : 0 < 144*ell by rewrite mulr_gt0 // ltr0n.
  by lra.
- have le : 145*ell <= 256*ell by rewrite ler_pM2r // ler_nat.
  by lra.
by rewrite ltr0n ler_nat.
Qed.
End FailureTotalMass.
