(** OpenAI (2026), Lemma 7.2. The selected count on each fitting disk. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart .
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureBaseCount.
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
Local Notation Dom0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` Dom0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation F := (fun z : bundle => p0 (pi (set_val z))).
Local Notation proj w := (measure_pushforward F (measure_with_density V0 (real_total_integrand w))).
Local Notation nu := (measure_pushforward p0 mu0).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Local Notation ref Xi := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation blk z t := (psi @` ob m (T1 z) t : set (X n)).
Local Notation MO := (Hom (E m) (E n)).
Local Notation CO := (Hom (E n) (E m)).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Variables (A0 : R) (DM : E m -> MO) (DC : E n -> CO).
Local Notation metric := (@aer_failure_base_metric R m l p q f y ell P0 G0 k A0 DM DC).
Local Notation sys z a := (aer_dilation_chart (T1 z) a dom DM W chi psi DC).
Local Notation frame0 z a := (aer_selection_chart A0 A0 S0 (blk z a)
  (blk z (4* a)) a (sys z a)).
Local Notation core t := (cb m y (t* ell)).

Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation D := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).
Local Notation tau := (fun A => (D A + Lambda A)%E).
Local Notation l0 := ((2:R)^+m).
Local Notation cost1 := (l0*(1+l0* k^+2)).
Variables (B0 t : R).
Local Notation loss q0 := (cost1+A0*((8+4* q0%:R)* B0)).
Local Notation law := (aer_patch_count_law n m k A0 A0 B0 t).
Local Notation chartvar j0 := (@aer_chart_variation R n m S0 U0 V0 K0 chi psi j0).
Local Notation wide z a := (blk z (4* a)).
Local Notation local0 z a := (ob m (T1 z) a).
Hypotheses (ep : 0 < ell) (bounds : metric) (context : geo) (select : law).

(** Source for [aer_failure_base_count]: blueprint ce:failed
    and eq:lt:weighted-scalar. Use the same chart to identify
    the integer and to estimate the variation after this
    identification. Keep the actual local defect in the
    second estimate. *)
Theorem aer_failure_base_count z a d :
    core 66 z -> 0 < a -> a <= ell/2 -> 0 <= d <= t ->
    (tau (wide z a) <= (d* a^+m)%:E)%E ->
    exists j0 rho, [ /\ chartvar j0 rho,
      (rho (local0 z a) <= (a^+m*(loss j0* d))%:E)%E &
      forall sigma, chartvar j0 sigma ->
      (sigma (local0 z a) <= (loss j0)%:E * tau (wide z a))%E ].
Proof.
move=> zz ap small /andP[dn dt] low.
have [room sys0] := @aer_failure_base_selection R m l p q f y ell P0 G0 k
  A0 DM DC ep bounds z a zz ap small.
have high := exprn_gt0 m ap.
have norm : (((a^+m)^-1)%:E * tau (wide z a) <= d%:E)%E.
  have nn : (0 <= ((a^+m)^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
  apply: (le_trans (lee_wpmul2l nn low)).
  by rewrite -EFinM lee_fin mulrCA mulVf ?gt_eqF // mulr1.
have [j0 pick] := @select S0 U0 tube Xi (fun _ => 0) true V0 P
  _ _ a d _ context sys0 dn dt norm.
have ch := aer_failure_metric_chart bounds.
have chart := aer_failure_chart_system ch.
have qa := (aer_failure_chart_compact ch).2.
have [rho var] := @aer_failure_chart_variation R m l p q f y ell U V P0 G0 k ch
  Xi P j0 context.
exists j0,rho; split; first exact var.
- destruct var as [mn [rn [mm [rm tv]]]].
  exact (aer_patch_variation chart qa tv ap room pick).
move=> sigma tv0; destruct tv0 as [mn [rn [mm [rm tv]]]].
have bound := aer_patch_defect chart qa tv context select ap room sys0.
have paid := le_trans norm (ltac:(by rewrite lee_fin) : (d%:E <= t%:E)%E).
exact (bound tube paid (ex_intro _ d (ex_intro _ B0 pick))).
Qed.
End FailureBaseCount.
