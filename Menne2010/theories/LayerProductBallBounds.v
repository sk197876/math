(** Menne (2010), 3.1, p. 379.
    For a local product of horizontal Lebesgue
    measure and a transverse Radon measure, a closed
    ambient ball contains its central horizontal
    section and lies in the product of the two
    coordinate balls. These two comparisons keep the
    exact horizontal ball volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanMetricProduct EuclideanBlockProjection
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanBallVolume EuclideanClosedBallVolume
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity MetricClosedBalls
  EuclideanClosedBallCompact ProductMeasure ProductRectangleValue.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LayerProductBallBounds.
Variables (R : realType) (k l : nat).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation Z := (inner_metric_space (IP (k+l))).
Local Notation NX := (inner_norm (IP k)).
Local Notation NY := (inner_norm (IP l)).
Local Notation NZ := (inner_norm (IP (k+l))).
Local Notation join := (@euclidean_block_join R k l).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation volume r := (euclidean_unit_ball_volume R k*r^+k).
Variable nu : set Y -> \bar R.
Hypotheses (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation measure_L := (@euclidean_lebesgue_is_measure R k).
Local Notation product := (product_measure measure_L measure_nu).

Theorem menne_layer_product_ball_bounds (x : X) (y : Y) (r : R) :
  0 <= r ->
  ((volume r)%:E * nu [set y] <=
    product (join @^-1` (@metric_closed_ball R Z (join (x,y)) r)) <=
    (volume r)%:E * nu (@metric_closed_ball R Y y r))%E.
Proof.
move=> nonnegative_r.
pose Bx := @metric_closed_ball R X x r.
pose By := @metric_closed_ball R Y y r.
pose D := join @^-1` (@metric_closed_ball R Z (join (x,y)) r).
have squares (u : X) (v : Y) :
    (NZ (join (x,y)-join (u,v)))^+2 = (NX (x-u))^+2 + (NY (y-v))^+2.
  by rewrite -euclidean_block_join_difference !inner_norm_sqr euclidean_block_join_inner.
have lower : (Bx `*` [set y]) `<=` D.
  move=> [u v] [hu hv].
  change (v = y) in hv; subst v.
  change (is_true (NX (x-u) <= r)) in hu.
  change (is_true (NZ (join (x,y)-join (u,y)) <= r)).
  rewrite -(ler_sqr (inner_norm_nonnegative _ _) nonnegative_r) squares subrr inner_norm0 expr0n // addr0.
  by rewrite (ler_sqr (inner_norm_nonnegative _ _) nonnegative_r).
have upper : D `<=` Bx `*` By.
  move=> [u v] huv.
  change (is_true (NZ (join (x,y)-join (u,v)) <= r)) in huv.
  have h : (NZ (join (x,y)-join (u,v)))^+2 <= r^+2.
    by rewrite (ler_sqr (inner_norm_nonnegative _ _) nonnegative_r).
  rewrite squares in h.
  split.
  - change (is_true (NX (x-u) <= r)).
    rewrite -(ler_sqr (inner_norm_nonnegative _ _) nonnegative_r).
    apply: le_trans _ h.
    by rewrite lerDl sqr_ge0.
  - change (is_true (NY (y-v) <= r)).
    rewrite -(ler_sqr (inner_norm_nonnegative _ _) nonnegative_r).
    apply: le_trans _ h.
    by rewrite lerDr sqr_ge0.
have mass_Bx : L Bx = (volume r)%:E := euclidean_closed_ball_normalized_volume x nonnegative_r.
have meas_Bx := @radon_compact_measurable R X L measure_L (@euclidean_lebesgue_radon R k) Bx
  (@euclidean_closed_metric_ball_compact R k x r).
have meas_By := @radon_compact_measurable R Y nu measure_nu radon_nu By
  (@euclidean_closed_metric_ball_compact R l y r).
have meas_y := @radon_compact_measurable R Y nu measure_nu radon_nu [set y] (@compact_set1 Y y).
have measure_product := product_measure_is_measure measure_L measure_nu.
have low := measure_mono measure_product lower.
have high := measure_mono measure_product upper.
rewrite (product_measure_rectangle_value measure_L measure_nu meas_Bx meas_y) mass_Bx in low.
rewrite (product_measure_rectangle_value measure_L measure_nu meas_Bx meas_By) mass_Bx in high.
by rewrite low high.
Qed.

End LayerProductBallBounds.
