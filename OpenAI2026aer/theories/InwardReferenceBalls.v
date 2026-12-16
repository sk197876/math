(** OpenAI (2026), Lemma 8.1. The reference masses of the comparison balls. *)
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

From Federer Require Import MetricClosedBalls EuclideanBallVolume
  EuclideanClosedBallCompact HausdorffMeasure CoveringFamilyUP.
From OpenAI2026aer Require Import DilationMetric DilationChart SelectionBounds
  InwardIsometry InwardMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardReferenceBalls.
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
Hypothesis ow : open W.
Local Notation closed := (@metric_closed_ball R X 0).
Local Notation patch r := (psi @` (@metric_open_ball R X 0 r)).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation c := (1/4:R).
Local Notation w := (euclidean_unit_ball_volume R m).
Local Notation volume x := (w*x^+m).


(** Source for [aer_inward_reference_window]: blueprint eq:in:localscalar.
    Shrink the fixed coordinate ball until the volume density
    is close to one. The other metric bounds need only be finite. *)
Lemma aer_inward_reference_window (e : R) :
  0 < e <= 1 ->
  exists a, 0 < a /\ forall r, 0 < r <= a ->
    (((1-e)*volume r)%:E <= Ha (patch r) <= ((1+e)*volume r)%:E)%E.
Proof.
move=> /andP[ep e1].
have [d [dp near]] := aer_inward_origin_bounds chart cm dc dm dist normal origin
  (divr_gt0 ep (ltr0n R 2)).
pose a := Num.min d 1.
have ap : 0 < a by rewrite /a lt_min dp ltr01.
have ad : a <= d by rewrite /a ge_min lexx.
have a1 : a <= 1 by rewrite /a ge_min lexx orbT.
have within x (cx : closed a x) : N x <= d.
  apply: (le_trans _ ad).
  by move: cx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have sub : closed a `<=` A by move=> x cx; have [ax _ _] := near _ (within x cx).
have [A0 [L [apos lpos regular]]] := aer_inward_base_metric chart cm dc dm
  (@euclidean_closed_metric_ball_compact R m 0 a) sub.
have pp : 0 < 1+e by lra.
have chart0 : aer_base_metric_bounds A M (closed a) a (1+e) L.
  have [_ lo hi second first] := regular a a1.
  constructor=> // x cx.
  have [_ _ le] := near _ (within x cx).
  rewrite ler_norml in le; move/andP: le=> [low high].
  apply/andP; split; last by lra.
  by rewrite -div1r ler_pdivrMr //; nra.
exists (a/4); split; first by lra.
move=> r /andP[rp small].
have room : closed (4*r) `<=` closed a.
  by move=> x cx; apply: (le_trans cx); lra.
have ra : r <= a by lra.
have sys := aer_dilation_selection_chart rp chart cm dc dm ow sub chart0 ra
  (le_trans a1 lpos) room.
have /andP[lo hi] := aer_patch_volume_bounds sys pp.
apply/andP; split; last by rewrite mulrA.
apply: (le_trans _ lo).
rewrite lee_fin -mulrA.
apply: (ler_wpM2r (mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2)
  (ltW (exprn_gt0 m rp)))).
by rewrite -div1r ler_pdivlMr //; nra.
Qed.

(** Source for [aer_inward_reference_balls]: blueprint eq:in:localscalar.
    Use the same inner and outer numerical bounds as in
    the comparison of the projected masses. *)
Theorem aer_inward_reference_balls (e : R) :
  0 < e <= 1/32 ->
  exists a, 0 < a /\ forall r, 0 < r <= a ->
    (((1-e)*volume ((c-2*e)*r))%:E <= Ha (patch (c*r)))%E /\
    (Ha (patch ((c+e)*r)) <= ((1+e)*volume ((c+3*e)*r))%:E)%E.
Proof.
move=> /andP[ep es].
have range : 0 < e <= 1 by apply/andP; split; lra.
have [a [ap volume0]] := aer_inward_reference_window range.
exists a; split=> // r /andP[rp small].
have bound := ler_wpM2r (ltW rp) es.
have pos := mulr_gt0 ep rp.
have inner : 0 < c*r <= a by apply/andP; split; lra.
have outer : 0 < (c+e)*r <= a by rewrite mulrDl; apply/andP; split; lra.
have wn := ltW (euclidean_unit_ball_volumeE R m).2.
split.
- apply: (le_trans _ (andP (volume0 _ inner)).1).
  rewrite lee_fin.
  apply: (ler_wpM2l (ltac:(by lra) : 0 <= 1-e)).
  apply: (ler_wpM2l wn).
  apply: lerXn2r; first exact (mulr_ge0 (ltac:(by lra) : 0 <= c-2*e) (ltW rp)).
  - exact (ltW (andP inner).1).
  by apply: (ler_wpM2r (ltW rp)); lra.
apply: (le_trans (andP (volume0 _ outer)).2).
rewrite lee_fin.
apply: (ler_wpM2l (addr_ge0 ler01 (ltW ep))).
apply: (ler_wpM2l wn).
apply: lerXn2r; first exact (ltW (andP outer).1).
- exact (mulr_ge0 (ltac:(by lra) : 0 <= c+3*e) (ltW rp)).
by apply: (ler_wpM2r (ltW rp)); lra.
Qed.
End InwardReferenceBalls.
