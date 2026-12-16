(** OpenAI (2026), Lemma 7.2. Control of the support in the domain of projection. *)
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
  ProjectionMass ReferenceWeight SelectionChart BaseDistance InwardChartRadius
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureWindowPlacement FailureWindowBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureWindowFit.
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

(** Source for [aer_failure_window_fit]: blueprint ce:failed.
    We keep both inclusions. The first is used in the
    estimates on the tube, the second in testing the first
    moment in the initial cylinder. *)
Record aer_failure_window_fit (r h : R) : Prop := {
  aer_failure_window_subset : U1 `<=` cyl r;
  aer_failure_window_domain : U1 `<=` U;
  aer_failure_window_height : forall x, U1 x -> measure_support mu x -> gap x <= h* ell;
  aer_failure_window_cover : forall x, measure_support mu x -> cyl r x ->
    disk 76 (hor x) -> U1 x
}.

(** Source for [aer_failure_window_fit_make]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the first derivative bound to
    compare the vertical coordinates at the two centres. *)
Theorem aer_failure_window_fit_make s h d C :
    0 < ell <= s -> N m y <= s -> N l (f y) <= s ->
    h <= 1/8 -> (3 <= d)%N -> 0 <= C <= 1/1024 ->
    jet (disk 80) f d 1 C -> minimal (disk 80) f ->
    cyl (512* s) `<=` U ->
    (forall x, measure_support mu x -> cyl (512* s) x -> disk 76 (hor x) ->
      gap x <= h* ell) -> aer_failure_window_fit (512* s) h.
Proof.
move=> sizes yy fy small dd /andP[cn tiny] jf [L [M [D [fld zero]]]] sub high.
have ub := @aer_failure_window_placement R m l p q f y ell s sizes yy fy.
have /andP[ep es] := sizes.
have cv := @aer_failure_ball_convex R m y (80* ell).
have local0 : @metric_closed_ball R (X m) y (79* ell) `<=` disk 80.
  have le : 79*ell < 80*ell by rewrite ltr_pM2r // ltr_nat.
  by move=> x hx; exact (le_lt_trans hx le).
have ch := @aer_failure_window_change R m l (disk 80) f d C L M D cv dd cn jf fld
  y ell ep tiny local0.
constructor=> //.
- by move=> x ux; exact (sub _ (ub x ux)).
- move=> x ux sx; apply: high sx (ub x ux) _.
  by move: ux=> [px _]; rewrite subr0.
move=> x sx cx ax.
apply: (@aer_failure_window_entrance R m l p q f y ell x ep ax _ ch).
apply: le_trans (high x sx cx ax) _.
have paid := ler_wpM2r (ltW ep) small.
by rewrite div1r [(_)^-1*ell]mulrC in paid.
Qed.
End FailureWindowFit.
