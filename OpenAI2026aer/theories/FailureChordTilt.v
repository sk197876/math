(** OpenAI (2026), Lemma 7.2. Tilt on a closed disk of the graph. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart FailureChordWeight ChartPullback InwardDual CompactPatchTest InwardLocalTest InwardChartMass FailureChartFacts CoordinateGradient FailureGraphCompact MassExcess CountIntegral TubeMoments InnerRestriction WeightedImage FailureSplitWeight TotalVariation .
From Federer Require Import LipschitzUP NormMetricScaleContinuity HausdorffClosedCoverAgreement
  BorelRegularMeasureUP CompactSupportFunctionUP RealNormUP NormMetric.
From Federer Require Import CompactSupportFunctionLattice MeasureAlmostBasic
  RealSubsetIntegralGraph RestrictedIntegralIdentity MeasureSubsetIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChordTilt.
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
Local Notation tilt := (aer_tube_tilt tube).
Local Notation D := (proj tilt).
Local Notation Lambda := (proj (ref Xi)).
Local Notation charge := (fun A => (sigma A + (D (psi @` A) + Lambda (psi @` A)))%E).
Local Notation cell z L := (cb m (T1 z) L).
Local Notation core t := (cb m y (t* ell)).
Local Notation mass := (aer_mass_excess S0 nu Ha Q%:R).
Local Notation crowd z r := (F @^-1` cb n (g z) r).
Local Notation raw z r w b :=
  (is_measure_integral (measure_restrict V0 (crowd z r)) (real_total_integrand w) b%:E).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).

(** Source for [aer_failure_chord_charge]: blueprint ce:failed,
    eq:ce:physicalparameters. Both the signed mass variation
    and the projection of the tilt are bounded by the sum. *)
Lemma aer_failure_chord_charge B :
    (sigma B <= charge B)%E /\ (D (psi @` B) <= charge B)%E.
Proof.
have integral := geo.2.2.2.2.2.1.
destruct (aer_failure_facts_variation facts) as [mn [rn [mh [rh tv]]]].
have md := @aer_weighted_image_measure R bundle (X n) V0 integral.1.1 F _
  (aer_tube_tilt_nonnegative tube).
have ml := @aer_weighted_image_measure R bundle (X n) V0 integral.1.1 F _
  (@aer_tube_weight_nonnegative R n m S0 U0 Xi (fun _ => 0) true).
have hi : (D (psi @` B) <= D (psi @` B)+Lambda (psi @` B))%E
  by exact: leeDl (measure_nonnegative ml _).
split; first exact: leeDl (le_trans (measure_nonnegative md _) hi).
apply: (le_trans hi); exact: leeDr (measure_nonnegative (aer_total_measure tv) _).
Qed.

(** Source for [aer_failure_chord_tilt]: blueprint ce:failed,
    eq:ce:limitidentities. Bound the raw integral of the tilt
    over the closed disk by the charge on the parameter cell. *)
Theorem aer_failure_chord_tilt z r b :
    core 66 z -> 0 < r -> 2* r <= ell/32 ->
    (charge (cell z (ell/8)) <= b%:E)%E ->
    exists v, raw z r tilt v /\ v <= b.
Proof.
move=> zz rp rr high.
have var := geo.2.2.2.2.2.1.1.
have proper := geo.2.2.2.2.2.2.2.1.
have dp := geo.2.2.2.2.2.2.2.2.
have small : r <= 4* ell by move: ep rr; lra.
have near : N m (z-y) <= 66* ell.
  by move: zz; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have [ck ks contains] := @aer_failure_graph_compact R m l p q f y ell ep ctrl z r zz small.
have md := @aer_projected_measurable R n m U0 V0 var p0 P dp (cb n (g z) r)
  (closed_borel_set (@metric_closed_ball_closed R (X n) (g z) r)).
have mz := @aer_projected_measurable R n m U0 V0 var p0 P dp _
  (closed_borel_set (compact_closed (@metric_hausdorff R (X n)) ck)).
have onS (v : bundle) : S0 (F v) := aer_tube_range tube (set_valP v).
have dist v (vv : crowd z r v) : N n (F v-g z) <= r.
  by move: vv; rewrite /preimage /metric_closed_ball /= metric_sym inner_metric_distanceE.
have inside : crowd z r `<=` F @^-1` (g @` cb m z r).
  by move=> v vv; exact (contains _ (onS v) (dist v vv)).
have [value iv] := aer_inner_restriction var proper ck ks mz md inside
  (@aer_tube_tilt_continuous R n m S0 U0 k tube) (aer_tube_tilt_nonnegative tube).
exists value; split=> //.
rewrite -lee_fin -(@aer_failure_split_integral R bundle V0 var.1 _ _ _ md iv).
apply: le_trans _ (le_trans (aer_failure_chord_charge _).2 high).
apply: (@aer_failure_split_minor R bundle V0 var.1 var.2 _ _ tilt tilt
  (aer_tube_tilt_nonnegative tube))=> v _ vv; split=> //.
have eqn : psi (chi (F v)) = F v.
  have [x hx eqn] := @aer_failure_chord_image R m l T p q frame f y ell P0 G0 k z r ep
    ch ctrl near rp rr (F v) (onS v) (dist v vv).
  rewrite -eqn /= (norm_coordinate_cancel (aer_failure_chart_system ch)
    ((aer_failure_chart_compact ch).2 _ hx)).
  by [].
exists (chi (F v))=> //.
have lo := @aer_failure_chord_lower R m l T p q frame f y ell P0 G0 k z ch ctrl (chi (F v)).
rewrite eqn in lo.
have bd := le_trans lo (ler_wpM2l (ler0n R 2) (dist v vv)).
apply: (le_trans bd); by move: ep rr; lra.
Qed.
End FailureChordTilt.
