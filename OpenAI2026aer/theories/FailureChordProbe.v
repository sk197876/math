(** OpenAI (2026), Lemma 7.2. Localisation of a continuous multiplier. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart FailureChordWeight ChartPullback InwardDual CompactPatchTest InwardLocalTest InwardChartMass .
From Federer Require Import LipschitzUP NormMetricScaleContinuity HausdorffClosedCoverAgreement
  BorelRegularMeasureUP CompactSupportFunctionUP RealNormUP NormMetric.
From Federer Require Import CompactSupportFunctionLattice MeasureAlmostBasic
  RealSubsetIntegralGraph RestrictedIntegralIdentity MeasureSubsetIntegral.
From OpenAI2026aer Require Import CoordinateGradient FailureChordPullback.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChordProbe.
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
Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Local Notation A0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` A0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation F := (fun z : bundle => p0 (pi (set_val z))).
Local Notation proj w := (measure_pushforward F (measure_with_density V0 (real_total_integrand w))).
Local Notation nu := (measure_pushforward p0 mu0).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Local Notation ref Xi := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).
Variables (z : X m) (r : R).
Local Notation rho x := (N n (psi x-g z)).
Hypotheses (ep : 0 < ell) (ch : data)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (near : N m (z-y) <= 66* ell).
Variables (h : X n -> R) (C : R).
Local Notation line := (real_line_metric R).
Local Notation test := (@aer_inward_continuous R (X n) S0 (fun _ => 0) 1).
Local Notation ob := (@metric_open_ball R (X m)).
Variable L0 : R.
Local Notation small := (cb m (T1 z) (2* r)).
Local Notation wide := (ob (T1 z) L0).
Local Notation patch0 := (psi @` K0 : set (X n)).
Local Notation probe := (@compactly_supported_continuous_functions R (X m)).
Local Notation pull := (fun x : X m => h (psi x)).
Local Notation back := (aer_chart_lift chi psi K0 pull).
Hypotheses (rp : 0 < r) (rr : 2* r <= ell/32)
  (gap0 : 2* r < L0) (large : L0 <= ell/8)
  (cn : 0 <= C) (ct : test h)
  (off : forall t, r <= N n (t-g z) -> h t = 0)
  (size : forall t, S0 t -> `|h t| <= C).

(** Source for [aer_failure_chord_probe]: blueprint ce:failed,
    eq:ce:limitidentities. The restriction of h to the graph
    need only be continuous there. Its pullback vanishes
    outside a compact subset of the parameter domain. *)
Theorem aer_failure_chord_probe :
    [ /\ probe pull, (forall x, `|pull x| <= C),
      real_function_support pull `<=` wide &
      forall t, S0 t -> back t = h t ].
Proof.
have pos := ep.
have step : ell/32 <= ell/2 by lra.
have near0 : wide `<=` K0.
  move=> x hx.
  apply: (@aer_failure_chart_cell R m l p q f y ell P0 G0 k ep ch z (ell/32) near step).
  have pad0 : L0 <= 4*(ell/32) by move: large; lra.
  exact (le_trans (ltW hx) pad0).
have zero x (nx : ~ small x) : pull x = 0.
  apply: off; rewrite leNgt; apply/negP=> low; apply: nx.
  have le := @aer_failure_chord_lower R m l T p q frame f y ell P0 G0 k z ch ctrl x.
  exact (le_trans le (ler_wpM2l (ler0n R 2) (ltW low))).
have chart := aer_failure_chart_system ch.
have inside x (wx : wide x) := (aer_failure_chart_compact ch).2 x (near0 x wx).
have into x (wx : wide x) := (norm_coordinate_backward_membership chart (inside x wx)).1.
have pad x (hx : small x) : nbhs x wide.
  exact (open_nbhs_nbhs (conj (@metric_open_ball_open R (X m) (T1 z) L0)
    (le_lt_trans hx gap0))).
split.
- apply: (@aer_chart_test_extension R (X m) wide small pull
    (@euclidean_closed_metric_ball_compact R m (T1 z) (2* r)) pad _ zero).
  exact (@aer_failure_chord_pullback R m n S0 W dom K0 chi psi chart
    (aer_failure_chart_compact ch).2 wide h near0 ct).
- move=> x; case: (pselect (small x))=> [sx|out].
  + exact (@size _ (@into _ (le_lt_trans sx gap0))).
  by rewrite (zero x out) normr0.
- have supp := @real_function_support_in_closed_set R (X m) pull small
    (@metric_closed_ball_closed R (X m) (T1 z) (2* r)) zero.
  by move=> x hx; exact (le_lt_trans (supp x hx) gap0).
move=> t st.
case: (pselect (patch0 t))=> [in0|out].
- rewrite (aer_chart_lift_on chi pull in0).
  move: in0=> [x kx <-].
  by rewrite /= (norm_coordinate_cancel chart ((aer_failure_chart_compact ch).2 _ kx)).
rewrite (aer_chart_lift_off chi pull out).
apply/esym; apply: off; rewrite leNgt; apply/negP=> low; apply: out.
exact (@aer_failure_chord_image R m l T p q frame f y ell P0 G0 k z r ep ch ctrl near
  rp rr t st (ltW low)).
Qed.
End FailureChordProbe.
