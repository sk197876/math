(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    On the compact part of a spherical chart, its actual differential
    is Lipschitz because the chart is of class two. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormRegularity NormDifferentialUP NormClassOneCompactLipschitz EllipticHessian CurrentMapDifferential
  EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartDifferentialLipschitz.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation H := (Hom X X).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).

Theorem giusti_8_5_chart_differential_lipschitz_on_compact (K : set E) :
  compact K -> K `<=` strip ->
  exists L : R, 0 <= L /\ forall x y, K x -> K y -> NH (D y-D x) <= L*NX (y-x).
Proof.
move=> hK hKU.
have hChart := @giusti_8_5_ball_boundary_chart_regular R n r hr 2%N.
have hClass := @elliptic_hilbert_differential_class R n.+1 n.+1 strip chart 1%N hChart.
have hClass1 := (@norm_class_firstP R X H NX NH GX GH strip D).1 hClass.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R n.+1)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have [L [_ [hL hLip]]] := @norm_class_one_compact_lipschitz R X H NX NH GX GH strip K D hClass1 hKU hKT.
exists L; split=> // x y hx hy.
have h := hLip y x hy hx.
by rewrite !real_norm_metric_distanceE in h.
Qed.
End BoundaryChartDifferentialLipschitz.
