(** OpenAI (2026), Lemma 7.2. Distances from a point on the fitted disk. *)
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
Section FailureGraphCore.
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

(** Source for [aer_failure_graph_core]: blueprint ce:failed.
    Points of the graph above the inner disk have a margin
    both at the horizontal boundary and at the two ends of
    the vertical interval. *)
Lemma aer_failure_graph_core z :
    core 72 z -> N m (p (g z)-y) <= 72* ell /\ N l (q (g z)-f y) <= ell/8.
Proof.
move=> zz.
have [h v] := aer_failure_graph_origin ctrl z.
rewrite subr0 in h; rewrite subr0 in v.
have ep0 := ep.
have ay : disk 80 y by rewrite /metric_open_ball /= mdistxx mulr_gt0 ?ltr0n.
have az : disk 80 z.
  have le : 72* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  exact (le_lt_trans zz le).
have le := aer_failure_graph_change_height ctrl az ay.
move: zz; rewrite /metric_closed_ball /= (metric_sym y) inner_metric_distanceE=> zz.
rewrite h v; split=> //.
by lra.
Qed.

(** Source for [aer_failure_graph_centre]: blueprint ce:failed.
    Apply the mass bound from the first cylinder at the
    ambient centre of a comparison ball. *)
Lemma aer_failure_graph_centre z s :
    core 72 z -> ell <= s -> N m y <= s -> N l (f y) <= s -> cb n 0 (512* s) (g z).
Proof.
move=> zz es yy fy.
have [hz vz] := aer_failure_graph_core zz.
have hp := inner_norm_triangle (IP m) (p (g z)-y) y.
have vp := inner_norm_triangle (IP l) (q (g z)-f y) (f y).
rewrite subrK in hp; rewrite subrK in vp.
have le := @aer_horizontal_distance R m l 0 p q T (mk2_8_2_projections_menne frame) (g z).
rewrite !subr0 in le.
rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
by have ep0 := ep; lra.
Qed.
End FailureGraphCore.
