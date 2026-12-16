(** Kolasiński, Lemma 10.11. The base projection compares
    Lebesgue measure to graph measure. In the corresponding
    coordinates a nearest point of the smooth model controls the
    vertical error. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import LipschitzUP MetricClosedBalls HausdorffMeasure HausdorffLipschitzImages
  MeasureUP MeasureBasic EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Projection.
Variables (R : realType) (Z : metricType R) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (p : Z -> X) (F : X -> Z) (A : set X).

Theorem mk2_10_11_graph_measure_comparison :
  is_metric_lipschitz_bound setT p 1 -> (forall y, A y -> p (F y) = y) ->
  forall B, B `<=` A ->
    (@euclidean_lebesgue_measure R m B <= @hausdorff_measure R Z m (F @` B))%E.
Proof.
move=> p_lip left_inverse B B_A.
have image : p @` (F @` B) = B.
  apply/seteqP; split.
  - move=> y [z [x Bx <-] <-].
    by rewrite (left_inverse x (B_A x Bx)).
  - move=> y By; exists (F y); first by exists y.
    exact: left_inverse _ (B_A y By).
have bound := @hausdorff_lipschitz_image_bound R Z X p 1 m p_lip (F @` B).
by rewrite image expr1n mul1e (euclidean_hausdorff_spherical_lebesgue B).1 in bound.
Qed.

End Projection.

Section VerticalError.
Variables (R : realType) (X Y Z : metricType R).
Variables (p : Z -> X) (q : Z -> Y) (F : X -> Z) (f h : X -> Y).
Variables (D : set X) (M : set Z) (a : Z) (rho Lambda : R).

Theorem mk2_10_11_vertical_error_bound :
  is_metric_lipschitz_bound setT p 1 -> is_metric_lipschitz_bound setT q 1 ->
  is_metric_lipschitz_bound D h Lambda ->
  (forall z, M z -> mdist a z < 2*rho -> D (p z) /\ q z = h (p z)) ->
  forall y w, D y -> p (F y) = y -> q (F y) = f y ->
    mdist a (F y) < rho -> M w -> mdist (F y) w < rho ->
    mdist (f y) (h y) <= (1+Lambda)*mdist (F y) w.
Proof.
move=> p_lip q_lip h_lip model y w Dy pF qF near Mw nearest_small.
have near_w : mdist a w < 2*rho.
  have twice : 2*rho = rho+rho by ring.
  by rewrite twice; exact: le_lt_trans (metric_triangle a (F y) w) (ltrD near nearest_small).
have horizontal := p_lip.2 (F y) w I I.
rewrite pF mul1r in horizontal.
have [Dpw qw] := model w Mw near_w.
have vertical := q_lip.2 (F y) w I I.
rewrite qF qw mul1r in vertical.
have graph := h_lip.2 (p w) y Dpw Dy.
rewrite (metric_sym (p w) y) in graph.
rewrite mulrDl mul1r.
apply: le_trans (metric_triangle (f y) (h (p w)) (h y)) _.
exact: lerD vertical (le_trans graph (ler_wpM2l h_lip.1 horizontal)).
Qed.

End VerticalError.
