(** OpenAI (2026), Lemma 7.2. Estimates in units of the initial radius. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureWindowFit FailureJetBounds FailureScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureWindowSize.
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
Variables (Q d e h0 : nat) (s C0 : R).
Local Notation M := (s^+d).
Local Notation b := (M*(ell/s)^+e.-1).
Local Notation hf := (@aer_failure_window_fit R m l p q f y ell U V (512* s) (C0* b)).
Local Notation initial := (@aer_failure_bounds R m l p q U V Q (512* s)).
Local Notation fit := (@aer_fit_patch_data R m l T p q 0 U V Q frame
  (512* s) s ell M C0 e d h0 y f).

(** Source for [aer_failure_window_size_bounds]: blueprint
    eq:ce:physicalparameters. Both tolerances are bounded by
    the first scale, and hence by the threshold for the jet. *)
Lemma aer_failure_window_size_bounds :
    (3 <= d < e)%N -> 0 < ell <= s -> s <= 1 ->
    0 < C0 -> C0* s <= 1/1024 ->
    [ /\ 0 < b <= M, M <= s, ell^+e <= b & 0 < C0* b <= 1/8 ].
Proof.
move=> /andP[d3 de] es su cp tiny.
have dp : (0 < d)%N := leq_trans (isT : (0 < 3)%N) d3.
have [bm ms eb] := aer_failure_tolerance (introT andP (conj dp de)) es su.
split=> //; apply/andP; split.
- by have /andP[bp _] := bm; rewrite mulr_gt0.
have /andP[_ le] := bm.
apply: le_trans (ler_wpM2l (ltW cp) (le_trans le ms)) _.
by apply: le_trans tiny _; rewrite !div1r lef_pV2 ?posrE ?ltr0n // ler_nat.
Qed.

(** Source for [aer_failure_window_size_data]: blueprint ce:failed,
    eq:ce:physicalparameters and eq:ce:moment. The vertical centre
    is in the initial cylinder by the zeroth order jet estimate. *)
Theorem aer_failure_window_size_data :
    (3 <= d < e)%N -> 0 < ell <= s -> s <= 1 -> N m y <= s ->
    0 < C0 -> C0* s <= 1/1024 -> initial -> fit ->
    [ /\ hf, jet (disk 80) f d 1 (C0* s) & minimal (disk 80) f ].
Proof.
move=> de es su yy cp tiny [sub _ _] [jf mf high _ _].
have [bm ms eb /andP[bp small]] := aer_failure_window_size_bounds de es su cp tiny.
have /andP[ep es0] := es.
have sp := lt_le_trans ep es0.
have unit := aer_failure_unit_jet (introT andP (conj sp su)) (ltW cp) jf.
have ay : disk 80 y by rewrite /metric_open_ball /= mdistxx mulr_gt0 ?ltr0n.
have fy : N l (f y) <= s.
  have le : C0* M <= 1.
    apply: le_trans (ler_wpM2l (ltW cp) ms) _.
    by apply: le_trans tiny _; rewrite div1r invf_le1 ?ler1n ?ltr0n.
  apply: le_trans (aer_glued_jet_value jf ay) _.
  by have := ler_wpM2r (ltW sp) le; rewrite mul1r.
have /andP[d3 _] := de.
split=> //.
exact (@aer_failure_window_fit_make R m l T p q frame f y ell U V s (C0* b) d
  (C0* s) es yy fy small d3 (introT andP (conj (ltW (mulr_gt0 cp sp)) tiny)) unit mf sub high).
Qed.
End FailureWindowSize.
