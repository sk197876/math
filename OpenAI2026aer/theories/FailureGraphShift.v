(** OpenAI (2026), Lemma 7.2. Moving between the vertical and the normal displacements. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraph FailureTaylor FailureGraphControl.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureGraphShift.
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

Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation core t := (cb m y (t* ell)).

Hypothesis ctrl : @aer_failure_graph_control R m l p q f y ell.

(** Source for [aer_failure_graph_shift]: blueprint ce:failed,
    after eq:ce:limits. Estimate the two displacements at
    the same point by projection. *)
Lemma aer_failure_graph_shift x u :
    disk 80 (hor x) -> disk 80 u ->
    N m (hor x-u) <= N n (x-g u) /\
    gap x <= (1+1/1024)* N n (x-g u).
Proof.
move=> hx au.
have [h v] := aer_failure_graph_origin ctrl u.
have [p1 q1] := menne_projection_contract (mk2_8_2_projections_menne frame) (x-g u).
rewrite (linB (hom_linear p)) in p1.
rewrite (linB (hom_linear q)) in q1.
rewrite subr0 in h; rewrite subr0 in v.
rewrite h in p1; rewrite v in q1.
rewrite subr0; split=> //.
have le := aer_failure_graph_change_height ctrl au hx.
rewrite subr0 -[u-p x]opprB inner_normN in le.
have tri := inner_norm_triangle (IP l) (q x-f u) (f u-f (p x)).
rewrite addrA subrK in tri.
rewrite mulrDl mul1r.
apply: le_trans tri _; apply: lerD q1 _.
by apply: le_trans le _; apply: (ler_wpM2l _ p1); rewrite div1r invr_ge0 ler0n.
Qed.

(** Source for [aer_failure_graph_height]: blueprint ce:failed,
    after eq:ce:limits. This comparison is also used to
    locate the footpoint of the point of failure. *)
Lemma aer_failure_graph_height x d k :
    0 < ell -> patch d k -> U1 x ->
    N m (hor x-hor (pn x)) <= N n (x-pn x) /\
    gap x <= 2* N n (x-pn x).
Proof.
move=> ep geom ux.
have hx : disk 80 (hor x).
  have le : 76* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  by rewrite subr0; exact (lt_trans ux.1 le).
have [u au eqn] := aer_tube_range (aer_failure_patch_nearest geom) ux.
have au0 : disk 80 u.
  have le : 79* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  exact (lt_trans au le).
have [low high] := aer_failure_graph_shift hx au0.
rewrite -eqn (aer_failure_graph_origin ctrl u).1; split=> //.
have one : (1:R)/1024 <= 1 by rewrite div1r invf_le1 ?ler1n ?ltr0n.
apply: le_trans high _; apply: (ler_wpM2r (inner_norm_nonnegative (IP n) _)).
by lra.
Qed.
End FailureGraphShift.
