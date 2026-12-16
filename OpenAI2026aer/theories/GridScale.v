(** OpenAI (2026), Lemma 6.2. The half-open cubes at successive depths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds.
From HytonenKairema2012 Require Import AdjacentGridCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridScale.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
(** Source for [aer_grid_side]: blueprint eq:pk:cube-range.
    Start the forest at side one. The balls to be covered
    have radius strictly less than seven over one hundred
    and twenty. *)
Definition aer_grid_side (k : nat) : R := (2^+k)^-1.

(** Source for [aer_grid_side_positive]: blueprint eq:pk:cube-range. *)
Lemma aer_grid_side_positive k : 0 < aer_grid_side k.
Proof. by rewrite /aer_grid_side invr_gt0 exprn_gt0 ?ltr0n. Qed.

(** Source for [aer_grid_side_half]: blueprint pk:reverse,
    construction of the grids. *)
Lemma aer_grid_side_half k : aer_grid_side k.+1 = aer_grid_side k/2.
Proof. by rewrite /aer_grid_side exprS invfM mulrC. Qed.

(** Source for [aer_grid_cube]: blueprint pk:reverse,
    construction of the grids. The sign of the displacement
    changes at every subdivision. *)
Definition aer_grid_cube (t : 'I_m -> int) (a : nat * label) : set Y :=
  hk_grid_cube (aer_grid_side a.1) (~~ odd a.1) a.2 t.
End GridScale.
