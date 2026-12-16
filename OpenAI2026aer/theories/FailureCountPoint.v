(** OpenAI (2026), Lemma 7.2. Displacement of the test under projection. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl ChartPullback FailureSplitRoom FailureCountPlacement CoordinateGradient ReferenceArea RealIntegrals FitTestLayers FailureCountLift .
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
Section FailureCountPoint.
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
Variables (u : X m -> R) (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation line := (real_line_metric R).
Local Notation horizontal := (fun x : X n => u (H0 x)).
Local Notation at0 := (fun v : bundle => horizontal (pos v)).
Local Notation lifted := (fun v : bundle => moved u (F v)).
Hypotheses (tu : @aer_fit_test R m 1%N u)
  (off : forall z, ~ box z -> u z = 0).

(** Source for [aer_failure_count_point]: blueprint ce:failed,
    eq:ce:physicalparameters. Account for the zero extension
    from the compact parameter set before using the Lipschitz
    estimate for the horizontal test. *)
Lemma aer_failure_count_point x :
    U0 x -> moved u (p0 x) = horizontal (p0 x).
Proof.
move=> ux; case: (pselect (area (p0 x)))=> hit.
- exact (@aer_failure_count_lift_on R m l p q f y ell P0 G0 k ch u _ hit).
rewrite (aer_chart_lift_off chi (scaled u) hit); symmetry; apply: off=> bz.
have [back sub _] := @aer_failure_count_box R m l p q f y ell P0 G0 k ep ch ctrl.
have [v av eqn] := sub _ bz.
have same := back v av.
have sz : S0 (p0 x) := aer_tube_range tube ux.
have eq0 : H1 (H0 (p0 x)) = p0 x.
  move: sz=> [z dz eq0]; rewrite -eq0 /= (aer_failure_graph_origin ctrl z).1.
  by rewrite scalerA mulfV ?(gt_eqF ep) // scale1r subrK.
by apply: hit; rewrite -eq0 -eqn same.
Qed.

(** Source for [aer_failure_count_change]: blueprint ce:failed.
    Divide the displacement by the fitting radius exactly
    once when estimating the error in the horizontal mass. *)
Lemma aer_failure_count_change x D :
    U0 x -> N n (x-p0 x) <= D* ell ->
    `|moved u (p0 x)-horizontal x| <= D.
Proof.
move=> ox near; rewrite (aer_failure_count_point ox) distrC.
have le := @aer_fit_test_distance R m u 0%N 1 ler01 tu.1 (H0 x) (H0 (p0 x)).
rewrite mul1r (@aer_failure_count_units R m y ell ep) in le.
apply: le_trans le _; rewrite mulrC ler_pdivrMr //.
exact (le_trans (@aer_failure_split_horizontal R m l T p q frame x (p0 x)) near).
Qed.
End FailureCountPoint.
