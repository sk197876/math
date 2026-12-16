(** OpenAI (2026), Lemma 6.2. Nesting at all depths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale GridSubdivision PackingForest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridForest.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation cube := (@aer_grid_cube R m).

(** Source for [aer_grid_nested]: blueprint pk:reverse,
    construction of the grids. Follow the point of intersection
    through consecutive generations. *)
Lemma aer_grid_nested t k h (i j : label) x :
    cube t (k,i) x -> cube t ((k+h)%N,j) x ->
    cube t ((k+h)%N,j) `<=` cube t (k,i).
Proof.
elim: h k i=> [k i|h ih k i].
- rewrite addn0=> qi qj; by rewrite (aer_grid_unique qi qj); move=> y.
rewrite addnS -addSn=> qi qj.
have [r [qr sub]] := aer_grid_child qi.
by move=> y qy; apply: sub; exact (ih k.+1 r qr qj y qy).
Qed.

(** Source for [aer_grid_forest]: blueprint pk:packing,
    hypothesis on the forest of cubes. No convention on
    points of zero mass is used in this argument. *)
Theorem aer_grid_forest (t : 'I_m -> int) :
    @aer_packing_forest Y [the countType of (nat * label)%type] (cube t) fst.
Proof.
move=> [k i] [l j] /= kl x ix jx; split.
- have eqn : l = (k+(l-k))%N by rewrite addnC subnK.
  by rewrite eqn in jx *; exact (aer_grid_nested ix jx).
by move=> eqn; subst l; rewrite (aer_grid_unique ix jx).
Qed.
End GridForest.
