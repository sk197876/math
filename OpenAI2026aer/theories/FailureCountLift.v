(** OpenAI (2026), Lemma 7.2. The integral on the compact graph. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl ChartPullback FailureSplitRoom FailureCountPlacement CoordinateGradient ReferenceArea RealIntegrals .
From Federer Require Import LipschitzUP NormMetricScaleContinuity HausdorffClosedCoverAgreement
  BorelRegularMeasureUP CompactSupportFunctionUP RealNormUP NormMetric.
From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCountLift.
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

Local Notation area := (psi @` K0 : set (X n)).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation Y0 := (fun z : X m => (ell^-1 *: (z-y) : X m)).
Local Notation Y1 := (fun z : X m => (ell *: z + y : X m)).
Local Notation H0 := (fun z : X n => Y0 (hor z)).
Local Notation H1 := (fun z : X m => g (Y1 z)).
Local Notation box := (cb m 0 67).
Local Notation core t := (cb m y (t* ell)).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation HT0 := (measure_pushforward H0 (measure_restrict Ha area)).
Local Notation int mu1 f0 a := (is_measure_integral mu1 (real_total_integrand f0) a%:E).
Local Notation scaled u := (fun z : X m => u (Y0 (T0 z))).
Local Notation coordinates nu0 := (measure_pushforward chi (measure_restrict nu0 area)).
Local Notation moved u := (aer_chart_lift chi psi K0 (scaled u)).
Hypotheses (ep : 0 < ell) (ch : data)
  (ctrl : @aer_failure_graph_control R m l p q f y ell).

(** Source for [aer_failure_count_lift_on]: blueprint
    eq:ce:physicalparameters. The affine change of coordinates
    cancels in evaluating the horizontal test. *)
Lemma aer_failure_count_lift_on (u : X m -> R) x :
    area x -> moved u x = u (H0 x).
Proof.
move=> ax; rewrite (aer_chart_lift_on chi (scaled u) ax).
by rewrite /= (aer_inward_inverseK y (aer_failure_chart_change ch)).
Qed.

(** Source for [aer_failure_count_reference_integral]: blueprint
    ce:failed. The lifted test vanishes off the compact graph.
    Apply the two changes of variables on this same set. *)
Theorem aer_failure_count_reference_integral (u : X m -> R) I :
    is_measure_subset_integral Ha S0 (real_total_integrand (moved u)) I%:E ->
    int HT0 u I.
Proof.
move=> hi.
have chart := aer_failure_chart_system ch.
have [ck ka] := aer_failure_chart_compact ch.
have cp := aer_chart_compact_image chart ck ka.
have mm := @hausdorff_measure_is_measure R (X n) m.
have md := borel_regular_borel_measurable mm (@hausdorff_measure_borel_regular R (X n) m)
  (closed_borel_set (compact_closed (@metric_hausdorff R (X n)) cp)).
have off x (out : ~ area x) : moved u x = 0 := aer_chart_lift_off chi (scaled u) out.
have nil x (out : ~ S0 x) : moved u x = 0.
  apply: off=> -[v kv eqn]; apply: out.
  by rewrite -eqn; exact (norm_coordinate_backward_membership chart (ka v kv)).1.
have gi := (@real_subset_integral_total R (X n) Ha S0 (moved u) (moved u)
  I%:E (fun _ _ => erefl) nil).1 hi.
have si := (@real_subset_integral_total R (X n) Ha area (fun x => u (H0 x))
  (moved u) I%:E (@aer_failure_count_lift_on u) off).2 gi.
apply: (@aer_real_pushforward R (X n) (measure_restrict Ha area)
  (measure_restrict_is_measure mm area) (X m) H0 u I).
exact ((@restricted_integral_zero_extension_iff R (X n) Ha mm area _ I%:E md).2 si).
Qed.
End FailureCountLift.
