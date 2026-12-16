(** OpenAI (2026), Lemma 7.2. Positive second moment forces separated pairs. *)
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
From Federer Require Import EuclideanBallVolume.
From OpenAI2026aer Require Import FailureSplitApplication FailureSplitEconomy
  FailureSplitGoal FailureSplitPrepare.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplit.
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


Variables (Q d e h0 : nat) (C0 k kappa C t0 A v : R).
Local Notation goal := (@aer_failure_split R m l T p q frame Q d e h0 C0 k kappa C t0 A v).
Local Notation omega := (euclidean_unit_ball_volume R m).

(** Source for [aer_failure_split_make]: blueprint ce:failed,
    eq:ce:physicalparameters and eq:ce:charge. Apply the
    estimate in the original coordinates and before
    changing the centre of the fitted graph. The three
    constants are independent of every fitted function
    and of the two radii. *)
Theorem aer_failure_split_make :
    (0 < m)%N -> (0 < l)%N -> (0 < Q)%N ->
    (6 <= d)%N -> (d+4 < e)%N ->
    0 < C0 -> 1 <= k -> 0 < kappa -> 0 < C -> 0 < t0 ->
    1 <= A -> 0 < v ->
    exists u b0 h, [ /\ 0 < u, 0 < b0, 0 < h & goal u b0 h ].
Proof.
move=> mp lp qp d6 de cp k1 kp pos tp a1 vp.
have kn := le_trans ler01 k1.
have ap := lt_le_trans ltr01 a1.
destruct (@aer_failure_split_prepare R m l Q e h0 qp C0 k A v mp cp kn ap vp)
  as [u [A1 [B1 [t1 [C1 [tc [d1 [Cp [Cb [D0 [p1 [gamma [delta [price
    [unit gp area [law control av pp valid] [test choose]]]]]]]]]]]]]]]].
exists u,(gamma/12),(A1^-1*omega*(4*delta)^+m/2/2^+m/(2*64^+m)); split=> //;
  first exact (andP unit).1.
move=> U V op integral stat s ell y f /andP[ep es] su yy r M b disk g S S0
  pn p0 U1 U0 V0 pos0 foot proj initial fit /andP[bp bm] ms eb tiny jet0
  geom big slope hf ctrl P0 G0 tube Xi P sigma facts w near0 T0 T1 psi cell D Lambda
  paid I0 moment value.
have eu := le_trans es su.
have bu := le_trans bm (le_trans ms su).
have sp := lt_le_trans ep es.
have s1 := le_trans su (andP unit).2.
have ord : (d < e)%N := leq_ltn_trans (leq_addr 4 d) de.
have power : ell^+e <= b*ell := @aer_failure_split_power R u ell e
  (introT andP (conj ep eu)) s d ord (introT andP (conj sp s1)).
have bounds := choose ell b (introT andP (conj ep eu)) (introT andP (conj bp bu)) power.
destruct fit as [jf mf height ref centre].
have fy : N l (f y) <= s.
  have ay : disk 80 y by rewrite /disk /metric_open_ball /= mdistxx mulr_gt0 ?ltr0n.
  have high := le_trans (ler_wpM2l (ltW cp) ms) tiny.
  have le : C0*M <= 1 by apply: le_trans high _; rewrite div1r invf_le1 ?ler1n ?ltr0n.
  apply: le_trans (aer_glued_jet_value jf ay) _.
  by have := ler_wpM2r (ltW sp) le; rewrite mul1r.
exact (@aer_failure_split_application R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 C0 b tube Xi P sigma ep ctrl facts qp A1 B1 t1 C1 tc d1 Cp Cb
  r d e h0 D0 v gamma delta price p1 geom hf integral.1 centre test bounds av
  pp valid w law near0 slope A s I0 control es yy fy integral initial paid moment value).
Qed.
End FailureSplit.
