(** OpenAI (2026), Lemma 7.2. Compact enlargements of ambient balls on the graph. *)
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
From Federer Require Import LipschitzUP MetricLipschitzCompactImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureGraphCompact.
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

Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell).
Local Notation box z r := (g @` cb m z r : set (X n)).

(** Source for [aer_failure_graph_reach]: blueprint ce:failed.
    Use the norm of the horizontal projection to keep the
    whole preimage of a comparison ball in a compact set. *)
Lemma aer_failure_graph_reach z r :
    core 66 z -> r <= 4* ell -> cb m z r `<=` disk 72.
Proof.
move=> zz small u zu.
have tri := metric_triangle y z u.
move: zz zu; rewrite /metric_closed_ball /metric_open_ball /= => h g0.
by have e0 := ep; lra.
Qed.

(** Source for [aer_failure_graph_compact]: blueprint ce:failed
    and eq:st:proper. This is the compact set used with the
    proper projection over the inner disk. *)
Theorem aer_failure_graph_compact z r :
    core 66 z -> r <= 4* ell ->
    [ /\ compact (box z r), box z r `<=` S0 &
      forall u, S0 u -> N n (u-g z) <= r -> box z r u ].
Proof.
move=> zz small.
have sub := aer_failure_graph_reach zz small.
have big : disk 72 `<=` disk 80.
  have le : 72* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  by move=> x ax; exact (lt_trans ax le).
have az : disk 80 z.
  have le : 66* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  exact (le_lt_trans zz le).
split.
- apply: (@metric_lipschitz_compact_image R (X m) (X n) (cb m z r) g
    (@euclidean_closed_metric_ball_compact R m z r)).
  exists 2; split; first by rewrite ltr0n.
  split; first by rewrite ler0n.
  move=> x w hx hw; rewrite !inner_metric_distanceE.
  exact (andP (aer_failure_graph_distances ctrl (big x (sub x hx)) (big w (sub w hw)))).2.
- by move=> _ [x hx <-]; exists x=> //; exact (sub x hx).
move=> _ [x ax <-] near; exists x=> //.
rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
exact (le_trans (andP (aer_failure_graph_distances ctrl (big _ ax) az)).1 near).
Qed.
End FailureGraphCompact.
