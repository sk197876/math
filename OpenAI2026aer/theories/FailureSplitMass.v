(** OpenAI (2026), Lemma 7.2. Upper bound on a small cell. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitMass.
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
Local Notation foot := (fun z : bundle => (chi (F z) : X m)).
Local Notation mass := (measure_pushforward foot
  (measure_with_density V0 (real_total_integrand E0))).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation grow := ((Q%:R+1)*omega*2^+m).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).

(** Source for [aer_failure_split_measure]: blueprint ce:failed.
    Use the position of the footpoint in the affine
    coordinates to index all cells. *)
Lemma aer_failure_split_measure : @is_measure R (X m) mass.
Proof.
exact (@aer_weighted_image_measure R bundle (X m) V0 geo.2.2.2.2.2.1.1.1 foot E0
  (fun z => sqr_ge0 (len (pos z)))).
Qed.

(** Source for [aer_failure_split_lower]: blueprint ce:failed.
    The original ambient ball projects into the small
    parameter ball covered by the cells. *)
Lemma aer_failure_split_lower w I :
    is_measure_integral (measure_restrict V0 (F @^-1` cb n (g w) (ell/4096)))
      (real_total_integrand E0) I%:E ->
    (I%:E <= mass (cb m (T1 w) (ell/512)))%E.
Proof.
move=> hi.
have integral := geo.2.2.2.2.2.1.
have dp := geo.2.2.2.2.2.2.2.2.
have var := integral.1.
have ma := @aer_projected_measurable R n m U0 V0 var p0 P dp _
  (closed_borel_set (@metric_closed_ball_closed R (X n) (g w) (ell/4096))).
rewrite -(@aer_failure_split_integral R bundle V0 var.1 _ E0 _ ma hi).
apply: (@aer_failure_split_minor R bundle V0 var.1 var.2 _ _ E0 E0
  (fun z => sqr_ge0 (len (pos z)))).
move=> z sz hz; split; last exact (lexx _).
exact (@aer_failure_split_extension R m l T p q frame f y ell P0 G0 k ep ch ctrl
  (F z) w hz).
Qed.

Variables (s r : R) (w a : X m).
Hypotheses (near0 : N m (y-w) < 30*ell) (centre : cb m (T1 w) (ell/512) a)
  (rp : 0 < r) (room : ell/512+128*r <= ell/8)
  (height : h*ell <= r/4).

(** Source for [aer_failure_split_close]: blueprint ce:failed.
    The displacements are small compared with the
    cell radius on the whole support. *)
Lemma aer_failure_split_close x :
    U0 x -> measure_support mu0 x -> cb m a (r/2) (chi (p0 x)) ->
    cb n (g (T0 a)) (2*r) x.
Proof.
move=> ux sx hx.
have [sub ka _] := @aer_failure_split_large R m l p q f y ell P0 G0 k ep ch w a r
  near0 centre rp room.
have small : r/2 <= 128*r by move: rp; lra.
have kz := sub _ (le_trans hx small).
have le := (@aer_failure_split_map R m l p q f y ell P0 G0 k ep ch ctrl).2 _ _ ka kz.
have [in0 eqn] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _
  (aer_tube_range tube ux).
change (mdist (psi a : X n) x <= 2*r).
rewrite eqn in le.
have len0 : mdist (p0 x : X n) x <= r/4.
  rewrite metric_sym inner_metric_distanceE.
  exact (le_trans (aer_failure_facts_height facts ux sx) height).
apply: (le_trans (metric_triangle _ _ _) (le_trans (lerD le len0) _)).
by move: (ler_wpM2l (ler0n R 2) hx) rp; lra.
Qed.

(** Source for [aer_failure_split_cap]: blueprint ce:failed.
    Bound the square of the height by its supremum
    and use the growth estimate at twice the radius. *)
Theorem aer_failure_split_cap :
    0 < h -> ell <= s -> N m y <= s -> N l (f y) <= s ->
    is_local_integral_varifold V ->
    @aer_failure_bounds R m l p q U V Q (512*s) ->
    (mass (cb m a (r/2)) <= (grow*2^+m*h^+2*ell^+2*r^+m)%:E)%E.
Proof.
move=> hp es yy fy integral start.
have int0 := geo.2.2.2.2.2.1.
have var := int0.1.
pose L := cb n (g (T0 a)) (2*r).
have mL : measure_measurable V0 (pos @^-1` L).
  apply: (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)).
  exact (borel_function_preimage (continuous_borel_function (@aer_position_continuous R n m U0))
    (closed_borel_set (@metric_closed_ball_closed R (X n) _ _))).
have bd : (mass (cb m a (r/2)) <= ((h*ell)^+2)%:E * mu0 L)%E.
  apply: (@aer_failure_split_upper R bundle V0 var.1 var.2 _ _ E0 _
    mL (exprn_gt0 2 (mulr_gt0 hp ep))).
  move=> z sz hz; have [ux sx] := @aer_bundle_support R n m U0 V0 var z sz.
  split; first exact (aer_failure_split_close ux sx hz).
  exact (lerXn2r 2 (inner_norm_nonnegative (IP n) _) (ltW (mulr_gt0 hp ep))
    (aer_failure_facts_height facts ux sx)).
have [_ _ close] := @aer_failure_split_large R m l p q f y ell P0 G0 k ep ch w a r
  near0 centre rp room.
have zz : cb m y (72*ell) (T0 a).
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE; move: ep; lra.
have large : 0 < 2*r <= 512*s by apply/andP; move: room rp ep; split; lra.
have cost := @aer_failure_local_mass R m l T p q frame f y ell U V Q s ep es yy fy ctrl
  integral start (T0 a) (2*r) zz large.
apply: (le_trans bd).
apply: (le_trans (lee_wpmul2l (ltac:(by rewrite lee_fin sqr_ge0) : (0 <= ((h*ell)^+2)%:E)%E)
  cost)).
by rewrite -EFinM lee_fin !exprMn le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureSplitMass.
