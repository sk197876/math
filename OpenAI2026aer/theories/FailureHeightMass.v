(** OpenAI (2026), Lemma 7.2. The mass above a ball on the graph. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction.
From Federer Require Import MeasureNullModification RadonSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureHeightMass.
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
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation core t := (cb m y (t* ell)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation foot := (fun z : bundle => p0 (pos z)).
Local Notation len := (fun z : bundle => N n (pos z-foot z)).
Local Notation base z u := (cb n (g z) u).
Local Notation crowd z u := (foot @^-1` base z u).

Variable k : R.
Variable tube : @aer_nearest_tube R n m S0 U0 k.

(** Source for [aer_failure_height_mass]: blueprint ce:failed,
    eq:ce:limits. Enlarge the ambient ball by the bound
    for the height on the support. *)
Lemma aer_failure_height_mass z r b :
    allard_local_varifold V0 ->
    (forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= b) ->
    (V0 (crowd z r) <= mu0 (base z (b+r)))%E.
Proof.
move=> var height.
pose D := (measure_support V0 `&` crowd z r).
have same : V0 (crowd z r) = V0 D.
  apply: (@measure_null_modification_value R bundle V0 var.1 (crowd z r) D _
    (radon_support_complement_null var.1 var.2)).
  move=> v nv; have sv : measure_support V0 v by apply: contrapT.
  by split=> [hv|[_ hv]].
rewrite same; apply: (measure_mono var.1)=> v [sv rv].
have [uv sx] := @aer_bundle_support R n m U0 V0 var v sv.
have hv := @height _ uv sx.
have tri := inner_norm_triangle (IP n) (pos v-p0 (pos v)) (p0 (pos v)-g z).
rewrite addrA subrK in tri.
move: rv; rewrite /preimage /metric_closed_ball /= !(metric_sym (g z : X n))
  !inner_metric_distanceE=> rv.
exact (le_trans tri (lerD hv rv)).
Qed.

(** Source for [aer_failure_height_neighbourhood]: blueprint
    ce:failed. The position of a plane in the ambient ball
    need not belong to the support of the varifold. *)
Lemma aer_failure_height_neighbourhood z r (a : X n) t :
    disk 72 z -> N n (a-g z)+t <= r/2 ->
    pos @^-1` ob n a t `<=` crowd z r.
Proof.
move=> az budget v hv.
have sz : S0 (g z) by exists z.
have nearest := (federer1959_nearest_point_specification (aer_tube_unique tube
  (set_valP v))).1.
have le := inner_nearest_minimal_law nearest (subset_closure sz).
have first := inner_norm_triangle (IP n) (pos v-a) (a-g z).
rewrite addrA subrK in first.
have second := inner_norm_triangle (IP n) (p0 (pos v)-pos v) (pos v-g z).
rewrite addrA subrK -[p0 (pos v)-pos v]opprB inner_normN in second.
move: hv; rewrite /preimage /metric_open_ball /metric_closed_ball /= (metric_sym a)
  (metric_sym (g z : X n)) !inner_metric_distanceE=> hv.
change (is_true (N n (pos v-p0 (pos v)) <= N n (pos v-g z))) in le.
have tot := le_trans first (lerD (ltW hv) (lexx _)).
rewrite [leRHS]addrC in tot.
have low := le_trans tot budget.
apply: le_trans second _.
apply: le_trans (lerD (le_trans le low) low) _.
by rewrite -splitr.
Qed.
End FailureHeightMass.
