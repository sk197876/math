(** OpenAI (2026), Lemma 7.2. The estimate on the restricted bundle. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior MassExcess InwardSignedWeight ChartPullback FailureSignedSize FailureChartCell FailureChartFacts FailureSignedLocal FailureSignedTransfer .
From Federer Require Import BorelFunctionBasic MeasureBasic.
From OpenAI2026aer Require Import CountIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureSignedBundle.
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

Variables (Q j0 : nat) (C t0 b A e : R).
Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H) (sigma : set (X m) -> \bar R).
Local Notation D := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).
Local Notation tau X0 := ((D X0 + Lambda X0)%E).
Local Notation mass := (aer_mass_excess S0 nu Ha (Q%:R:R)).
Local Notation back := (aer_chart_lift chi psi K0).
Local Notation int mu1 f0 a := (is_measure_integral mu1 (real_total_integrand f0) a%:E).
Local Notation core t := (cb m y (t* ell)).
Local Notation size := (@aer_failure_signed_size R m Q j0 A t0 e).
Local Notation kappa := (1/(4* j0%:R)).
Local Notation fact h :=
  (@aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h tube Xi P sigma).
Local Notation cell z := (cb m (T1 z) (ell/8)).
Local Notation charge := (fun X0 : set (X m) => (sigma X0 + tau (psi @` X0))%E).
Variables (z : X m) (u h : R).
Hypotheses (facts : fact h) (hh : h <= 1) (available : size u)
  (le : 0 < ell <= u) (be : 0 < b <= u) (lb : ell^+j0 <= b)
  (zz : core 66 z)
  (high : (charge (cell z) <= (A* b^+2* ell^+m)%:E)%E).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation wt := (ref Xi).
Local Notation penalty := (e* b^+2* ell^+m).

(** Source for [aer_failure_signed_bundle]: blueprint ce:failed,
    eq:ce:limitsign. It suffices to recognise the normalised
    test on the surface. The two weighted projections are
    carried by that surface. *)
Theorem aer_failure_signed_bundle (w : X m -> R) (v : X n -> R) a x y0 d :
    aer_inward_signed_weight (T1 z : X m) (ell/32) w ->
    (forall t, S0 t -> back w t = a* v t) ->
    mass v x -> int V0 (fun t => v (F t)* tilt t) y0 ->
    int V0 (fun t => v (F t)* wt t) d ->
    2*(a* x) <= a* y0+C*(a* d)+penalty.
Proof.
move=> weight agree ix iy id.
have ep := (andP le).1.
have pp := divr_gt0 ep (ltr0n R 32).
have ch := aer_failure_facts_coordinates facts.
have [ck ka] := aer_failure_chart_compact ch.
have lip := aer_inward_signed_lipschitz weight.
have c1 t v0 : `|w t-w v0|*(ell/32) <= 1* mdist (t : X m) v0.
  by rewrite mul1r; exact (lip t v0).
have ct := aer_inward_lipschitz_continuous pp ltr01 c1.
have bg := aer_chart_lift_borel (aer_failure_chart_system ch) ck ka (continuous_borel_function ct).
have [sf [tensor [dh [_ [_ [integral [_ [_ dp]]]]]]]] := aer_failure_facts_selection facts.
have cp := @aer_projected_continuous R n m U0 p0 P dp.
have signed := @aer_failure_signed_local R m l p q f y ell U V P0 G0 k Q j0 C t0 b A e
  tube Xi P sigma u h z facts hh available le be lb zz high.
apply: (@aer_failure_signed_transfer R [the topologicalType of bundle] (X n)
  V0 integral.1.1 integral.1.2 F cp S0 (fun t => aer_tube_range tube (set_valP t))
  v (back w) a bg agree Ha Q%:R tilt wt C penalty (@hausdorff_measure_is_measure R (X n) m)
  (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S0 U0 k tube)
  (@aer_tube_weight_nonnegative R n m S0 U0 Xi (fun _ => 0) true)
  (@aer_tube_weight_continuous R n m S0 U0 k tube Xi (fun _ => 0) true sf tensor dh)
  x y0 d _ ix iy id).
by move=> l0 b0 d0; exact (signed w l0 b0 d0 weight).
Qed.
End FailureSignedBundle.
