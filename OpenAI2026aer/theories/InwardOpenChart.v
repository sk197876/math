(** OpenAI (2026), Lemma 8.1. The shifted open chart for the application of the signed estimate. *)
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

From Federer Require Import NormOpenPreimage NormLinearDomainLaws NormClassZeroTopology
  InnerNormTopologyAdapters InnerConvex MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardAffine InwardRecentre.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenChart.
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
Variables (z : X) (P G : Hom E E) (l : R).
Hypotheses (change : @aer_inward_change R E N P G) (lp : 0 < l).
Local Notation T := (aer_inward_affine z P).
Local Notation U := (aer_inward_inverse z G).
Local Notation D := (T @^-1` A).
Local Notation f := (fun x => psi (T x)).
Local Notation g := (fun y => U (phi y)).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation wide := (ob z (5* l)).
Local Notation ball := (ob 0 (33* l/8)).
Local Notation K := (cb 0 (41* l/10)).
Local Notation W0 := (W `&` (g @^-1` ball)).
Local Notation base := (S `&` W0).
Local Notation full := (@aer_inward_coordinate_system R E V N NV GN GV z P G
  change A psi W phi S 2%N chart).
Hypothesis room : wide `<=` A.


(** Source for [aer_inward_shifted_ball]: blueprint eq:sx:signed:ball.
    Keep two margins about the fourfold closed ball. The smaller
    margin is for the measure restriction. The larger one gives
    an open domain for the new chart. *)
Lemma aer_inward_shifted_ball :
  [ /\ is_inner_convex ball, open ball, compact K, K `<=` ball &
    forall x, ball x -> wide (T x) ].
Proof.
split.
- have same : ball = [set x : E | N (x-0) < 33* l/8].
    by apply: funext=> x; rewrite /metric_open_ball /= (metric_sym (0:X)) inner_metric_distanceE.
  rewrite same; exact (@norm_open_ball_convex R E N GN 0 (33* l/8)).
- exact (@metric_open_ball_open R X 0 (33* l/8)).
- exact (@euclidean_closed_metric_ball_compact R m 0 (41* l/10)).
- by move=> x kx; apply: (le_lt_trans kx); move: lp; lra.
move=> x bx.
apply: (le_lt_trans (@aer_inward_affine_radii R m z P G change x).1).
by have low : @mdist R X 0 x < 33* l/8 := bx; move: lp; lra.
Qed.

(** Source for [aer_inward_shifted_surface]: blueprint eq:in:bulksigned.
    The restriction to the open parameter ball is a coordinate
    system on a relatively open subset of the original base.
    Its image is the entire new base. *)
Theorem aer_inward_shifted_surface :
  [ /\ open W0, ball `<=` D, f @` ball = base &
    is_norm_coordinate_system GV GN base W0 ball g f 2%N ].
Proof.
have [_ op _ _ into] := aer_inward_shifted_ball.
have bd : ball `<=` D by move=> x bx; exact (@room _ (into _ bx)).
have oball := (inner_norm_openP hA ball).1 op.
have cf := norm_coordinate_class_forward full.
have cg := norm_coordinate_class_backward full.
have ow := @norm_class_zero_open_preimage R V E NV N GV GN W ball g
  (norm_class_continuous cf) oball.
have same : f @` ball = base.
  apply/seteqP; split.
  - move=> _ [x bx <-].
    have [sy wy] := norm_coordinate_backward_membership full (bd x bx).
    by split=> //; split=> //; rewrite /preimage /= (norm_coordinate_cancel full (bd x bx)).
  move=> y [sy [wy by0]]; exists (g y)=> //.
  exact (norm_coordinate_base_inverse full sy wy).
split=> //.
constructor.
- apply: (@norm_class_open_restriction R V E NV N GV GN W W0 g 2 (@subIsetl _ _ _) _ cf).
  move=> y wy; exact ((norm_domain_interior_neighbourhood GV W0 y).2 (ow y wy)).
- apply: (@norm_class_open_restriction R E V N NV GN GV D ball f 2 bd _ cg).
  move=> x bx; exact ((norm_domain_interior_neighbourhood GN ball x).2 (oball x bx)).
- by move=> y [_ by0].
- rewrite same; apply/seteqP; split.
  + by move=> y hy; exact (conj hy hy.2).
  by move=> y [hy _].
move=> x bx; exact (norm_coordinate_cancel full (bd _ bx)).
Qed.

(** Source for [aer_inward_shifted_class]: blueprint eq:st:chart.
    Preserve the full order of differentiability on the
    open ball, including orders above two. *)
Lemma aer_inward_shifted_class j :
  norm_class GN GV A psi j -> norm_class GN GV ball f j.
Proof.
move=> original.
have [_ op _ _ into] := aer_inward_shifted_ball.
have oball := (inner_norm_openP hA ball).1 op.
have [_ bd _ _] := aer_inward_shifted_surface.
have smooth := @aer_inward_preimage_class R E V N NV GN GV z P G change A psi j original.
apply: (@norm_class_open_restriction R E V N NV GN GV D ball f j bd _ smooth).
move=> x bx; exact ((norm_domain_interior_neighbourhood GN ball x).2 (oball x bx)).
Qed.

Variable M : E -> H.
Hypotheses (dm : forall x, A x -> has_norm_differential N NV A psi x (M x))
  (iso : forall v, NV (M z (P v)) = N v).

(** Source for [aer_inward_shifted_derivative]: blueprint eq:st:centre.
    The derivative of the restricted chart is the original
    derivative composed with the linear change. It is an
    isometry at zero. *)
Theorem aer_inward_shifted_derivative :
  exists (C1 : V -> Hom V E) (M1 : E -> H),
    [ /\ norm_class GN GO ball M1 1%N,
      (forall y, W0 y -> has_norm_differential NV N W0 g y (C1 y)),
      (forall x, ball x -> has_norm_differential N NV ball f x (M1 x)),
      (forall x, ball x -> M1 x = hom_comp (M (T x)) P) &
      forall v, NV (M1 0 v) = N v ].
Proof.
have [_ bd _ local0] := aer_inward_shifted_surface.
have [C1 [M1 [_ smooth dc dm1]]] := aer_chart_derivatives local0.
have diff x (bx : ball x) : M1 x = hom_comp (M (T x)) P.
  have der := @aer_inward_preimage_differential R E V N NV GN GV z P G change A psi
    x (M (T x)) (@dm _ (bd _ bx)).
  have d1 := dm1 x bx.
  exact (norm_differential_unique GN GV d1
    (norm_differential_restrict bd (norm_differential_interior d1) der)).
have origin : ball 0 by rewrite /metric_open_ball /= mdistxx; move: lp; lra.
exists C1,M1; split=> // v.
by rewrite (diff _ origin) hom_compE /aer_inward_affine (lin0 (hom_linear _)) add0r iso.
Qed.
End InwardOpenChart.
