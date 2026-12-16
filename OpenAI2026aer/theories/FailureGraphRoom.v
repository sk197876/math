(** OpenAI (2026), Lemma 7.2. Ambient balls in the restricted tube. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraph FailureTaylor FailureGraphControl FailureGraphCore.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureGraphRoom.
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

(** Source for [aer_failure_graph_flat_ball]: blueprint ce:failed.
    Compare the two projections separately. *)
Lemma aer_failure_graph_flat_ball z x :
    core 72 z -> N n (x-g z) <= ell/4 -> U1 x.
Proof.
move=> zz dist.
have [hz vz] := @aer_failure_graph_core R m l p q f y ell ep ctrl z zz.
have [le1 le2] := menne_projection_contract (mk2_8_2_projections_menne frame) (x-g z).
rewrite (linB (hom_linear p)) in le1.
rewrite (linB (hom_linear q)) in le2.
have tr1 := inner_norm_triangle (IP m) (p x-p (g z)) (p (g z)-y).
have tr2 := inner_norm_triangle (IP l) (q x-q (g z)) (q (g z)-f y).
rewrite addrA subrK in tr1; rewrite addrA subrK in tr2.
apply/aer_failure_windowE; have ep0 := ep; split.
- by lra.
by lra.
Qed.

(** Source for [aer_failure_graph_foot]: blueprint ce:failed.
    Minimality of the distance gives a bound for the
    movement of the base point in ambient space. *)
Lemma aer_failure_graph_foot z x d k :
    patch d k -> disk 79 z -> U1 x -> N n (pn x-g z) <= 2* N n (x-g z).
Proof.
move=> geom az ux.
have sz : S (g z) by exists z.
have nearest := (federer1959_nearest_point_specification
  (aer_tube_unique (aer_failure_patch_nearest geom) ux)).1.
have le := inner_nearest_minimal_law nearest (subset_closure sz).
have tri := inner_norm_triangle (IP n) (pn x-x) (x-g z).
rewrite addrA subrK -[pn x-x]opprB inner_normN in tri.
have twice (a : R) : 2*a = a+a by ring.
by rewrite twice; exact (le_trans tri (lerD le (lexx _))).
Qed.

(** Source for [aer_failure_graph_room]: blueprint ce:failed,
    after eq:ce:limits. The ambient ball used for the mean
    value inequality lies in the restricted tube. *)
Lemma aer_failure_graph_room z d k :
    patch d k -> core 66 z -> cb n (g z) (ell/4) `<=` U0.
Proof.
move=> geom zz x hx.
have mid : core 72 z by apply: le_trans zz _; rewrite ler_pM2r // ler_nat.
have az : disk 79 z by apply: le_lt_trans zz _; rewrite ltr_pM2r // ltr_nat.
move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE=> hx.
have ux := aer_failure_graph_flat_ball mid hx.
have near := aer_failure_graph_foot geom az ux.
have le := (menne_projection_contract (mk2_8_2_projections_menne frame) (pn x-g z)).1.
have hz := (aer_failure_graph_origin ctrl z).1.
rewrite subr0 in hz; rewrite (linB (hom_linear p)) hz in le.
have tri := inner_norm_triangle (IP m) (p (pn x)-z) (z-y).
rewrite addrA subrK in tri.
split=> //; rewrite /preimage /= subr0 /metric_open_ball /= (metric_sym y) inner_metric_distanceE.
move: zz; rewrite /metric_closed_ball /= (metric_sym y) inner_metric_distanceE=> zz.
apply: (le_lt_trans tri).
apply: (le_lt_trans (lerD (le_trans le near) zz)).
apply: (le_lt_trans (lerD (ler_wpM2l (ler0n R 2) hx) (lexx _))).
have price (u:R) : 0 < u -> 2*(u/4)+66*u < 72*u by move=> up; lra.
exact (price _ ep).
Qed.
End FailureGraphRoom.
