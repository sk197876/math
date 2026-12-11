(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    A smooth compactly supported vector test pulls back through the
    spherical chart to a smooth compactly supported test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanDistributionMeasureContext HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormClassZeroTopology NormDifferentialUP
  EllipticSystemForms.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartTest.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space hNX).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Variable B : set E.
Hypothesis hB : B `<=` U.
Hypothesis hOpen : forall x, B x -> norm_domain_interior NX B x.
Local Notation W := (chart @` B).

Theorem giusti_8_5_chart_test_pullback (theta : X -> Y) :
  is_elliptic_system_test W theta ->
  is_elliptic_system_test B (fun x => theta (chart x)).
Proof.
move=> [hSmooth [C [hC [hCW hOff]]]].
have hChart j := @giusti_8_5_ball_boundary_chart_regular R n r hr j.
split.
- move=> j.
  have h := @norm_class_composition R X X Y NX NX NY hNX hNX hNY
    U W chart theta j (hChart j) (hSmooth j).
  apply: (@norm_class_open_restriction R X Y NX NY hNX hNY _ B _ j _ hOpen h)=> x hx.
  split; first exact: hB.
  by exists x.
have hCU y : C y -> U y.
  move=> hy; have [x hx e] := hCW y hy.
  rewrite -e.
  exact (@giusti_8_5_ball_boundary_chart_strip R n r x (@hB x hx)).
have hCont : {in C, continuous (chart : E -> E)}.
  move=> x; rewrite inE=> hx.
  have h := @norm_class_zero_continuous_at R X X NX NX hNX hNX U chart x
    (norm_class_continuous (hChart 0%N)) (hCU x hx).
  exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n.+1 x)
    (continuous_comp h (@euclidean_distribution_norm_to_inner R n.+1 (chart x)))).
exists (chart @` C); split.
- apply: (@continuous_compact [the topologicalType of E] [the topologicalType of E] chart C).
  + exact (@continuous_in_subspaceT [the topologicalType of E] [the topologicalType of E] C chart hCont).
  exact: hC.
split.
- move=> y [x hx <-]; have [z hz <-] := hCW x hx.
  by rewrite giusti_8_5_ball_boundary_chart_involutive.
move=> x hx; apply: hOff=> hcx; apply: hx.
exists (chart x)=> //; exact: giusti_8_5_ball_boundary_chart_involutive.
Qed.
End BoundaryChartTest.
