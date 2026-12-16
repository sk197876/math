(** OpenAI (2026), Lemma 8.1. The projected masses of the comparison balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import MetricSubsetBackground MetricClosedBalls EuclideanBallVolume
  MeasureUP MeasureBasic MetricDensities MetricDensityNumericalBounds MeasureSupport
  PositiveRadiusLimits PositiveRadiusFiniteApproximation PartialFunctionUP MeasurePushforward
  InnerNearestUP CoveringFamilyUP.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement AllardLocalIntegralDensity.
From OpenAI2026aer Require Import NearestTube ProjectionMass InwardIsometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDensityBalls.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho) (origin : A 0).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation j := (fun x => J (M x)).
Local Notation b := (psi 0).
Variables (k Q : R) (tube : @aer_nearest_tube R n m S U k).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V0 : set L -> \bar R.
Hypothesis var : allard_local_varifold V0.
Local Notation mu := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward P mu).
Local Notation carrier := (U `&` measure_support mu).
Local Notation ball r := (@metric_closed_ball R Y b r).
Local Notation patch r := (psi @` (@metric_open_ball R X 0 r)).
Local Notation c := (1/4:R).
Local Notation w := (euclidean_unit_ball_volume R m).
Local Notation volume x := (w*x^+m).
Local Notation offset := (fun x : V => NV (x-P x)).
Local Notation height r e := (forall x : Y, carrier x -> s (P x) < r^+2 -> offset x <= e*r).
Hypothesis density : partial_function_graph (metric_density m mu) b Q%:E.


(** Source for [aer_inward_density_window]: blueprint eq:in:localscalar.
    The ambient density gives both bounds at all sufficiently
    small positive radii. *)
Lemma aer_inward_density_window (e : R) :
  0 < e -> exists d, 0 < d /\ forall r, 0 < r <= d ->
    (((Q-e)*volume r)%:E <= mu (ball r) <= ((Q+e)*volume r)%:E)%E.
Proof.
move=> ep.
have upper : (positive_radius_upper_limit (metric_ball_density m mu b) <= Q%:E)%E.
  by change (upper_metric_density m mu b <= Q%:E)%E; rewrite density.1.
have lower : (Q%:E <= positive_radius_lower_limit (metric_ball_density m mu b))%E.
  by change (Q%:E <= lower_metric_density m mu b)%E; rewrite density.2.
have [a [ap high]] := positive_radius_upper_finite_approximation upper ep.
have [d [dp low]] := positive_radius_lower_finite_approximation lower (divr_gt0 ep (ltr0n R 2)).
have pos : 0 < Num.min a d by rewrite lt_min ap dp.
exists (Num.min a d/2); split; first by lra.
move=> r /andP[rp le].
have rd : r < Num.min a d by lra.
rewrite lt_min in rd; move/andP: rd=> [ra rd].
apply/andP; split.
- apply: ltW; apply: (metric_ball_density_value_large rp).
  by apply: (lt_le_trans _ (low _ (andb_true_intro (conj rp rd)))); rewrite lte_fin; lra.
exact (metric_ball_density_value_bound rp (high _ (andb_true_intro (conj rp ra)))).
Qed.

(** Source for [aer_inward_projection_distance]: blueprint eq:in:localscalar. *)
Lemma aer_inward_projection_distance x :
  NV (P x-b) <= NV (x-b)+offset x.
Proof.
have eqn : P x-b = (x-b)-(x-P x).
  by rewrite opprB [P x - x]addrC addrACA subrr add0r addrC.
by rewrite eqn; apply: (le_trans (inner_norm_triangle hB _ _)); rewrite inner_normN.
Qed.

(** Source for [aer_inward_centre_coordinates]: blueprint eq:in:localscalar.
    The coarse factor two for the nearest point suffices
    to enter the neighbourhood with the sharper estimates. *)
Lemma aer_inward_centre_coordinates (d : R) :
  0 < d -> exists a, 0 < a /\ forall x,
    U x -> NV (x-b) <= a -> A (phi (P x)) /\ psi (phi (P x)) = P x /\
      N (phi (P x)) <= d.
Proof.
move=> dp.
have [sb wb] := norm_coordinate_backward_membership chart origin.
have [domain cont] := norm_class_continuous (norm_coordinate_class_forward chart) wb.
have [u0 [up inside]] := domain.
have [v [vp near]] := cont d dp.
have pos : 0 < Num.min u0 v by rewrite lt_min up vp.
exists (Num.min u0 v/4); split; first by lra.
move=> x ux nx.
have min0 := (federer1959_nearest_point_specification (aer_tube_unique tube ux)).1.
have bound := inner_nearest_minimal_law min0 (subset_closure sb).
have tri := aer_inward_projection_distance x.
have size : NV (P x-b) < Num.min u0 v by lra.
rewrite lt_min in size; move/andP: size=> [lo hi].
have wx := inside _ lo.
have eqn : b+(P x-b) = P x by rewrite addrC subrK.
have small := near _ wx hi.
rewrite eqn in wx small.
split; first exact (norm_coordinate_forward_range chart wx).
split; first exact (norm_coordinate_base_inverse chart (aer_tube_range tube ux) wx).
by rewrite (norm_coordinate_cancel chart origin) subr0 in small; exact (ltW small).
Qed.

(** Source for [aer_inward_projection_balls]: blueprint eq:in:localscalar.
    First locate the foot point in the full coordinate ball.
    The height bound on the tube then moves the inner and
    outer radii by at most e times the working radius. *)
Theorem aer_inward_projection_balls (e : R) :
  0 < e <= 1/32 ->
  exists a, 0 < a /\ forall r, 0 < r <= a -> height r e ->
    (((Q-e)*volume ((c-2*e)*r))%:E <= nu (patch (c*r)))%E /\
    (nu (patch ((c+e)*r)) <= ((Q+e)*volume ((c+3*e)*r))%:E)%E.
Proof.
move=> /andP[ep es].
have [a [ap mass]] := aer_inward_density_window ep.
have [d [dp near]] := aer_inward_origin_bounds chart cm dc dm dist normal origin
  (divr_gt0 ep (ltr0n R 2)).
have [h [hp coarse]] := aer_inward_centre_coordinates dp.
exists (Num.min a (Num.min d h)); split; first by rewrite !lt_min ap dp hp.
move=> r /andP[rp le] height0.
rewrite !le_min in le; move/andP: le=> [ra /andP[rd rh]].
have small := ler_wpM2r (ltW rp) es.
have pos := mulr_gt0 ep rp.
have inner : 0 < (c-2*e)*r <= a by rewrite mulrBl; apply/andP; split; lra.
have outer : 0 < (c+3*e)*r <= a by rewrite mulrDl; apply/andP; split; lra.
have approx x (nx : N x <= r) :
    A x /\ `|NV (psi x-b)-N x| <= e*r/2.
  have [ax bound _] := near _ (le_trans nx rd).
  split=> //; apply: (le_trans bound).
  by rewrite [e*r/2]mulrAC; exact (ler_wpM2l (ltW (divr_gt0 ep (ltr0n R 2))) nx).
have use x y (cx : carrier x) (ay : A y) (eqn : psi y = P x) (ny : N y < r) :
    offset x <= e*r.
  apply: (height0 x cx); rewrite -eqn (aer_inward_chart_square chart dist normal ay).
  by have := inner_norm_nonnegative hA y; rewrite !expr2; nra.
have mm := local_varifold_weight_is_measure var.
split.
- apply: (le_trans (andP (mass _ inner)).1).
  rewrite /measure_pushforward (aer_weight_on_support var (ball _)).
  apply: (measure_mono mm)=> x [cx bx].
  have nx : NV (x-b) <= (c-2*e)*r by move: bx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  rewrite mulrBl in nx.
  have [ay [eqn low]] := coarse x cx.1 (ltac:(by lra)).
  have [ax approx0 _] := near _ low.
  rewrite eqn ler_norml in approx0; move/andP: approx0=> [left _].
  have min0 := (federer1959_nearest_point_specification (aer_tube_unique tube cx.1)).1.
  have dist0 := inner_nearest_minimal_law min0
    (subset_closure (norm_coordinate_backward_membership chart origin).1).
  have tri := aer_inward_projection_distance x.
  have ny : N (phi (P x)) < r.
    have tiny := ler_wpM2r (inner_norm_nonnegative hA (phi (P x))) es.
    by rewrite mulrAC in left; lra.
  have bound := use x _ cx ay eqn ny.
  have second := (approx _ (ltW ny)).2.
  rewrite eqn ler_norml in second; move/andP: second=> [error _].
  exists (phi (P x))=> //.
  by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0; lra.
apply: (le_trans _ (andP (mass _ outer)).2).
rewrite /measure_pushforward (aer_weight_on_support var (P @^-1` _)).
apply: (measure_mono mm)=> x [cx [y iy eqn]].
have ny : N y < (c+e)*r by move: iy; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0.
rewrite mulrDl in ny.
have low : N y < r by lra.
have [ay approx0] := approx _ (ltW low).
have bound := use x _ cx ay eqn low.
rewrite eqn ler_norml in approx0; move/andP: approx0=> [_ upper].
have tri : NV (x-b) <= offset x+NV (P x-b).
  by have le := inner_norm_triangle hB (x-P x) (P x-b); rewrite addrA subrK in le.
by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE mulrDl; lra.
Qed.
End InwardDensityBalls.
