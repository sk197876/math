(** Giusti (2003), section 8.5 and Theorem 10.3. The spherical
    chart has unit absolute Jacobian, so it preserves scalar L²
    norms on the corresponding patches in both directions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz BallBoundaryChartImage.
From Giusti2003 Require Import BoundaryScalarMeasurePullback.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartPullbackLp.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable P : set E.
Hypothesis hP : P `<=` small.
Local Notation U := (chart @` P).
Local Notation mu := (measure_restrict Leb P).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation nu := (measure_restrict Leb U).
Local Notation hn := (measure_restrict_is_measure hLeb U).
Local Notation LP gamma f := (total_scalar_lp gamma (2:R)%:E f).
Local Notation N gamma f := (finite_total_scalar_lp_norm gamma (2:R)%:E f).

Theorem giusti_10_3_chart_pullback_scalar_lp (f : E -> R) :
  LP nu f ->
  LP mu (fun x => f (chart x)) /\
  N mu (fun x => f (chart x)) = N nu f.
Proof.
exact: (@giusti_8_5_scalar_measure_pullback_ltwo R E E chart mu nu hm hn
  (can_inj (@giusti_8_5_ball_boundary_chart_involutive R n r))
  (@giusti_8_5_ball_chart_restricted_pushforward R n r hr P hP) f).
Qed.
End BoundaryChartPullbackLp.
