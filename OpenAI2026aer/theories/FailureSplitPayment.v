(** OpenAI (2026), Lemma 7.2. Integration on the selected cell. *)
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
From Federer Require Import MeasureBasic EuclideanBallVolume BorelRegularMeasureUP
  RadonBorelRegularity RadonSupport.
From OpenAI2026aer Require Import CountIntegral WeightedImage BundleIntegrals
  FailureLocalMass FailureSplitRoom FailureSplitWeight.
From Federer Require Import RealNormUP.
From OpenAI2026aer Require Import FailureGraphRoom FailureGraphShift FailureSplitBump.
From Federer Require Import RealPower.
From OpenAI2026aer Require Import FailureSplitRestriction FailureSplitMoment.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitPayment.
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
Variables (Q : nat) (kappa C t0 h : R).
Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H) (sigma : set (X m) -> \bar R).
Local Notation D := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).

Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation len := (fun x : X n => N n (x-p0 x)).
Local Notation E0 := (fun z : bundle => (len (pos z))^+2).
Local Notation foot := (fun z : bundle => chi (F z)).
Local Notation mass := (measure_pushforward foot
  (measure_with_density V0 (real_total_integrand E0))).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation grow := ((Q%:R+1)*omega*2^+m).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).
Variables (a : X m) (r r0 : R) (d : nat).
Hypotheses (rp : 0 < r) (room : 128*r <= ell)
  (at0 : N m (T0 a-y) <= 32*ell) (small : h*ell <= r/4)
  (geom : patch d k)
  (hf : @aer_failure_window_fit R m l p q f y ell U V r0 h).
Local Notation cell := (ob m a (4*r)).
Local Notation region := (p0 @^-1` (psi @` cell)).
Local Notation piece := (cb m a (r/2)).
Local Notation c := (T0 a).
Local Notation plane := (fun x : X n => ell^-1 *: (hor x-y)).
Local Notation tn := (ell^-1 *: (c-y)).
Local Notation change := (aer_failure_chart_change ch).
Local Notation aft := (aer_inward_affineK y change).
Local Notation back := (aer_inward_inverseK y change).
Variables (t p1 C1 d1 v I w : R) (u : E m -> R) (F1 g1 : X n -> R).
Local Notation theta := (fun x : X n => u (plane x)).
Local Notation pow := (@real_power R).
Local Notation J1 := (fun x : X n => 2*(F1 x+h*ell*(4*t+t/pow t p1*pow (g1 x) p1))).
Local Notation cut := (measure_restrict mu0 region).
Local Notation int mu1 F0 z := (is_measure_integral mu1 (real_total_integrand F0) z%:E).

(** Source for [aer_failure_split_payment]: blueprint ce:failed.
    Use the support comparison on the bundle to
    estimate the measured moment on the half-ball.
    The two terms on the right are integrated with
    respect to the restricted weight on the larger ball. *)
Theorem aer_failure_split_payment :
    (forall x, 0 <= u x <= 1) ->
    (forall x, U0 x -> measure_support mu0 x -> piece (chi (p0 x)) ->
      region x /\ theta x = 1) ->
    measure_measurable mu0 region -> mu0 region = v%:E ->
    int cut F1 I -> int cut (fun x => pow (g1 x) p1) w ->
    0 < p1 -> 0 < t -> 0 <= w -> 0 <= h*ell ->
    pow (((4*r)^+m)^-1*w) p1^-1 <= C1*(4*r)*Num.sqrt d1 ->
    C1*(4*r)*Num.sqrt d1 <= t ->
    (forall x, U0 x -> measure_support mu0 x -> region x -> (len x)^+2*theta x <= J1 x) ->
    (mass piece <= (2*(I+h*ell*(4*t*v+t*(4*r)^+m)))%:E)%E.
Proof.
move=> unit plateau measurable volume fit moment pp tp wn hn root cap high.
have var := geo.2.2.2.2.2.1.1.
have mm := local_varifold_weight_is_measure var.
destruct (@aer_failure_split_moment R (X n) mu0 region p1 t (4*r) C1 d1 w (h*ell) v I
  m g1 F1 mm measurable volume fit moment pp tp (mulr_gt0 (ltr0n R 4) rp)
  wn hn root cap) as [z [value cost]].
apply: (le_trans _ (ltac:(by rewrite lee_fin) : (z%:E <=
  (2*(I+h*ell*(4*t*v+t*(4*r)^+m)))%:E)%E)).
apply: (@aer_failure_split_pay R n m U0 V0 (aer_tube_open tube) var
  (foot @^-1` piece) region E0 J1 z measurable value).
- move=> a0 sx hx.
  have [ux vx] := @aer_bundle_support R n m U0 V0 var a0 sx.
  have [bx one] := plateau _ ux vx hx.
  split=> //.
  by have le := high _ ux vx bx; rewrite one mulr1 in le.
move=> x ux sx rx; apply: (le_trans _ (high x ux sx rx)).
exact (mulr_ge0 (sqr_ge0 _) (andP (unit _)).1).
Qed.
End FailureSplitPayment.
