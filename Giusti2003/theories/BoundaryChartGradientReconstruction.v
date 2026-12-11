(** Giusti (2003), section 8.5 and Theorem 10.3. Composing
    the flattened gradient with the inverse chart differential
    recovers the original gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateTopology FiniteCoordinates FieldCoordinateFunctional
  InnerNorm Hom Bilinear CurrentMapDifferential NormClassOneUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity
  BallBoundaryChartInverse BoundaryChartEnergyIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartGradientReconstruction.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Local Notation push F := (@giusti_8_5_chart_gradient R n k r D F).

Theorem giusti_10_3_physical_gradient_coordinate (F : X -> H) x i j :
  strip x ->
  F x (e i) j = \sum_l D x (e i) l * push F (chart x) (e l) j.
Proof.
move=> hx.
have hChart := @giusti_8_5_ball_boundary_chart_regular R n r hr.
have [G [hG hInv]] := @giusti_8_5_ball_chart_inverse_differential R n r hr.
have eG y (hy : strip y) : G y = D y.
  symmetry; exact: (@current_map_differential_unique R n.+1 n.+1 strip chart y (G y)
    (norm_class_one_differential hG hy)).
have hx' := @giusti_8_5_ball_boundary_chart_strip R n r x hx.
have h0 : D (chart x) (D x (e i)) = e i.
  by rewrite -(@eG x hx) -(@eG (chart x) hx'); exact: (@hInv x hx).1.
have eF : push F (chart x) (D x (e i)) = F x (e i).
  by rewrite /giusti_8_5_chart_gradient hom_compE giusti_8_5_ball_boundary_chart_involutive h0.
rewrite -eF -{1}(@euclidean_coordinate_expansion R n.+1 (D x (e i))).
pose q := hom_comp (@field_coordinate_functional R k j) (push F (chart x)).
change (q (\sum_l D x (e i) l*:e l) = \sum_l D x (e i) l*q (e l)).
rewrite (linear_sum (hom_as_linear q)).
apply: eq_bigr=> l _.
change (q (D x (e i) l*:e l) = D x (e i) l*q (e l)).
by rewrite (linZ (hom_linear q)).
Qed.
End BoundaryChartGradientReconstruction.
