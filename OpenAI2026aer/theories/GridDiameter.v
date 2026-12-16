(** OpenAI (2026), Lemma 6.2. The diameter of a shifted cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds
  EuclideanCoordinateLoneBound InnerNorm.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale GridBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridDiameter.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation cube := (@aer_grid_cube R m).
Local Notation side := (@aer_grid_side R).

(** Source for [aer_grid_distance]: blueprint eq:pk:cube-range.
    The sum of the coordinate differences gives an upper
    bound for the distance, including at a lower face. *)
Lemma aer_grid_distance t a (x y : Y) :
    cube t a x -> cube t a y -> mdist x y <= m%:R* side a.1.
Proof.
move=> hx hy.
rewrite inner_metric_distanceE.
apply: le_trans (euclidean_coordinate_lone_bound _) _.
have eqn : m%:R* side a.1 = \sum_(i : 'I_m) side a.1.
  by rewrite sumr_const card_ord mulr_natl.
rewrite eqn.
apply: ler_sum=> i _; rewrite !ffunE.
change (`|x i-y i| <= side a.1).
pose c := @aer_grid_corner R m t a i.
have /andP[xl xr] : c <= x i < c+side a.1 := hx i.
have /andP[yl yr] : c <= y i < c+side a.1 := hy i.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_grid_in_ball]: blueprint eq:pk:cube-range.
    The upper bound on the side puts the whole cube
    in the ball used for the dilation estimate. *)
Lemma aer_grid_in_ball t a (x : Y) (r : R) :
    cube t a x -> side a.1 <= 40* r ->
    cube t a `<=` metric_closed_ball x (m%:R*(40* r)).
Proof.
move=> hx small y hy.
exact (le_trans (aer_grid_distance hx hy) (ler_wpM2l (ler0n R m) small)).
Qed.
End GridDiameter.
