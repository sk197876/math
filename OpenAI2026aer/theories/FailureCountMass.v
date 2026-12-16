(** OpenAI (2026), Lemma 7.2. Application of the variation bound to the horizontal test. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl ChartPullback FailureSplitRoom FailureCountPlacement CoordinateGradient ReferenceArea RealIntegrals FitTestLayers InwardChartMass MassExcess ProjectedComparison FailureCountTest.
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
Section FailureCountMass.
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
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R (X m)).
Variables (z : X m) (a : R) (u : X m -> R).
Local Notation room := (ob m (T1 z) (a* ell)).
Local Notation close := (cb m (T1 z) (a* ell/2)).
Hypotheses (ap : 0 < a) (tu : @aer_fit_test R m 1%N u)
  (off : forall v, a/4 <= N m (v-Y0 z) -> u v = 0).
Variables (Xi : E n -> J) (P : E n -> H).
Hypothesis context : aer_selection_tube k S0 Xi (fun _ => 0) true V0 P.

(** Source for [aer_failure_count_mass]: blueprint ce:failed
    and eq:lt:weighted-scalar. Test both measures on the
    compact parameter set. The integer here is still the
    integer selected by Lemma 2.5. *)
Theorem aer_failure_count_mass j0 rho d :
    aer_chart_variation S0 V0 K0 chi psi j0 rho ->
    (rho room <= d%:E)%E ->
    exists B I, [ /\ int nu (moved u) B,
      is_measure_subset_integral Ha S0 (real_total_integrand (moved u)) I%:E &
      `|B-j0%:R* I| <= d ].
Proof.
move=> var bound.
destruct var as [na [nr [ma [mr tv]]]].
have integral := context.2.2.2.2.2.1.
have proper := context.2.2.2.2.2.2.2.1.
have dp := context.2.2.2.2.2.2.2.2.
have chart := aer_failure_chart_system ch.
have [ck ka] := aer_failure_chart_compact ch.
have cp := aer_chart_compact_image chart ck ka.
have mm := @hausdorff_measure_is_measure R (X n) m.
have mn := measure_pushforward_is_measure p0 (local_varifold_weight_is_measure integral.1).
have ps : area `<=` S0.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (ka x kx)).1.
have [C1 [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have fm := aer_reference_area_finite chart ck ka cm dc dm.
have fn := @aer_projected_mass_finite R n m U0 V0 integral.1 p0 S0 area area
  proper cp ps (@subset_refl (X n) area).
have bn Z (bz : borel_set Z) := aer_projected_base_measurable integral dp bz.
have bm Z (bz : borel_set Z) := borel_regular_borel_measurable mm
  (@hausdorff_measure_borel_regular R (X n) m) bz.
have [kf cap supp] := @aer_failure_count_test R m l p q f y ell P0 G0 k
  ep ch z a u ap tu off.
destruct (@aer_inward_chart_action_bound R m n S0 W dom K0 chi psi chart ck ka nu Ha
  mn mm bn bm fn fm na nr ma mr j0%:R rho tv (scaled u) 1 d room
  (@metric_open_ball_open R (X m) (T1 z) (a* ell)) bound ler01 kf cap supp)
  as [v [[B [I [bi ii eqn]]] le]].
rewrite eqn mul1r in le.
by exists B,I.
Qed.
End FailureCountMass.
