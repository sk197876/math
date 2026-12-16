(** OpenAI (2026), Lemma 6.2. The finite family of shifts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridShifts.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation shifts := ({ffun 'I_m -> 'I_3}).

(** Source for [aer_grid_shift]: blueprint pk:reverse,
    construction of the grids. There are three choices
    of the displacement in each coordinate. *)
Definition aer_grid_shift (t : shifts) (i : 'I_m) : int := (t i)%:Z.

(** Source for [aer_grid_shifts]: Hytönen–Kairema (2012), p. 2,
    and blueprint pk:reverse. Use a finite type to index
    the family of grids. *)
Lemma aer_grid_shifts (u : 'I_m -> int) :
    (forall i, (0 <= u i < 3)%Z) ->
    exists t : shifts, aer_grid_shift t = u.
Proof.
move=> range.
have eqn i : u i = (`|u i|%N)%:Z by move: (range i); case: (u i).
have hi i : (`|u i| < 3)%N.
  by rewrite -ltz_nat -eqn; exact (andP (range i)).2.
exists [ffun i => Ordinal (hi i)]; apply: funext=> i.
by rewrite /aer_grid_shift ffunE /= -eqn.
Qed.

(** Source for [aer_grid_depth]: blueprint eq:pk:cube-range.
    A side strictly smaller than one has positive depth. *)
Lemma aer_grid_depth (k : int) :
    (2:R)^(-k) < 1 -> exists h : nat, k = h%:Z.
Proof.
case: k=> [k _|k small]; first by exists k.
have large : 1 <= (2:R)^+k.+1.
  by have h := ler_weXn2l (ler1n R 2) (leq0n k.+1); rewrite expr0 in h.
have small0 : (2:R)^+k.+1 < 1 := small.
by move: small0; rewrite ltNge large.
Qed.
End GridShifts.
