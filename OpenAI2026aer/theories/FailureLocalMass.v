(** OpenAI (2026), Lemma 7.2. Mass of ambient balls in the smaller tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl FailureGraphCore.
From Federer Require Import MeasureBasic EuclideanBallVolume.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureLocalMass.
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

Variables (Q : nat) (s : R).
Hypotheses (ep : 0 < ell) (es : ell <= s) (yy : N m y <= s) (fy : N l (f y) <= s)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q (512* s)).
Local Notation cost := ((Q%:R+1)* omega*2^+m).

(** Source for [aer_failure_local_mass]: blueprint ce:failed,
    after eq:ce:limits. Restrict the weight before applying
    the mass bound from the first cylinder. *)
Lemma aer_failure_local_mass z r :
    core 72 z -> 0 < r <= 512* s ->
    (mu0 (base z r) <= (cost* r^+m)%:E)%E.
Proof.
move=> zz rr.
have [sub _ grow] := start.
have at0 := @aer_failure_graph_centre R m l T p q frame f y ell ep ctrl z s zz es yy fy.
rewrite allard_local_open_restrict_weight.
exact (le_trans (measure_mono (local_varifold_weight_is_measure integral.1)
  (@subIsetl _ (base z r) U0)) (grow _ _ at0 rr)).
Qed.

(** Source for [aer_failure_local_bound]: blueprint ce:failed.
    Use a fixed multiple of the fitting radius for the mass
    on a whole family of balls. *)
Lemma aer_failure_local_bound z r L :
    core 72 z -> 0 < r -> r <= L* ell -> 0 < L <= 512 ->
    (mu0 (base z r) <= (cost* L^+m* ell^+m)%:E)%E.
Proof.
move=> zz rp rl /andP[lp big].
have bound := le_trans rl (ler_pM (ltW lp) (ltW ep) big es).
apply: (le_trans (aer_failure_local_mass zz (introT andP (conj rp bound)))).
rewrite lee_fin -[leRHS]mulrA -[L^+m*ell^+m]exprMn.
have pos : 0 <= cost by rewrite !mulr_ge0 ?addr_ge0 ?ler0n ?ler01
  ?exprn_ge0 //; exact (ltW (euclidean_unit_ball_volumeE R m).2).
exact (ler_wpM2l pos (lerXn2r m (ltW rp) (ltW (mulr_gt0 lp ep)) rl)).
Qed.
End FailureLocalMass.
