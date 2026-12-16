(** OpenAI (2026), Lemma 7.2. Bounds for the whole family of scalar tests. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureChartCell.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureBaseMetric.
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

(** Source for [aer_failure_base_metric]: blueprint ce:failed
    and lt:scalar. Specify bounds on the base chart before
    dilating about any of the centres. *)
Record aer_failure_base_metric (A0 : R) (DM : E m -> MO) (DC : E n -> CO) : Prop := {
  aer_failure_metric_chart : data;
  aer_failure_metric_large : 2 <= A0;
  aer_failure_metric_size : ell <= A0;
  aer_failure_metric_regular : norm_class (GN m) GO dom DM 1%N;
  aer_failure_metric_inverse : forall x, W x -> has_norm_differential (N n) (N m) W chi x (DC x);
  aer_failure_metric_derivative : forall z, dom z ->
    has_norm_differential (N m) (N n) dom psi z (DM z);
  aer_failure_metric_estimates : aer_base_metric_bounds dom DM K0 ell A0 A0
}.

End FailureBaseMetric.

Section FailureBaseConstants.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Variables (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).

(** Source for [aer_failure_base_constants]: blueprint ce:failed
    and lt:scalar. Choose the coefficient for Lemma 2.5 before
    taking the first fitting radius small. *)
Theorem aer_failure_base_constants k0 :
    (0 < m)%N -> 0 <= k0 ->
    exists A0 B0 t, [ /\ 2 <= A0, 0 <= B0, 0 < t,
      aer_patch_count_law n m k0 A0 A0 B0 t &
      forall f0 y0 r P1 G1, 0 < r <= 1 -> k0*(70* r) <= 1/6 ->
      @aer_failure_chart_data R m l p q f0 y0 r P1 G1 k0 ->
      exists DM DC, @aer_failure_base_metric R m l p q f0 y0 r P1 G1 k0 A0 DM DC ].
Proof.
move=> mp kn.
have [A0 [a2 metric]] := @aer_contact_base_metric R m n.
have ap := lt_le_trans (ltr0n R 2) a2.
have dim : (0 < m <= n)%N by rewrite mp leq_addr.
have [B0 [t [bn tp count]]] := @aer_patch_count_constants R n m k0 A0 A0 dim kn ap ap.
exists A0,B0,t; split=> // f0 y0 r P1 G1 /andP[rp r1] tiny ch.
have [DC [DM [_ cm dc dm]]] := aer_chart_derivatives (aer_failure_chart_system ch).
have [op cv] := aer_failure_chart_parameters ch.
have [ck sub] := aer_failure_chart_compact ch.
have size : r <= A0 by apply: le_trans r1 _; apply: le_trans _ a2; rewrite ler1n.
have low : k0* r <= 1.
  have le : r <= 70* r by apply: ler_peMl (ltW rp) _; rewrite ler1n.
  apply: le_trans (ler_wpM2l kn le) _.
  by apply: le_trans tiny _; rewrite div1r invf_le1 ?ltr0n ?ler1n.
exists DM,DC; constructor=> //.
apply: (metric _ _ _ DM 4 k0 r isT kn (ltW rp) low cv sub _
  (aer_failure_chart_class ch) (aer_failure_chart_derivatives ch)
  (aer_contact_interior_reference_metric (aer_failure_chart_reference ch)) cm dm).
move=> x hx.
move: hx; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN=> hx.
exact (le_trans (ler_wpM2l kn hx) tiny).
Qed.
End FailureBaseConstants.
