(** OpenAI (2026), Lemma 6.2. The grid gives a partition. *)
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

Section GridSubdivision.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
(** Source for [aer_grid_child]: Hytönen–Kairema (2012), p. 2,
    and blueprint pk:reverse, construction of the grids.
    Every point of the parent belongs to a child contained
    in the parent. *)
Lemma aer_grid_child t k (j : label) x :
    (@aer_grid_cube R m t) (k,j) x ->
    exists i, (@aer_grid_cube R m t) (k.+1,i) x /\
      (@aer_grid_cube R m t) (k.+1,i) `<=` (@aer_grid_cube R m t) (k,j).
Proof.
rewrite /aer_grid_cube /= aer_grid_side_half.
pose e : int := if ~~ odd k then 1 else -1.
pose child (b : 'I_m -> bool) r := (2* j r + e* t r + (b r)%:Z)%Z.
have cut := @hk_grid_split R m _ (~~ odd k) j t (@aer_grid_side_positive R k).
move=> hx; have [b hb] := (cut x).1 hx.
exists [ffun r => child b r].
have eqn : [ffun r => child b r] = child b :> ('I_m -> int)
  by apply: funext=> r; rewrite ffunE.
rewrite eqn; split=> // y hy.
by apply: (cut y).2; exists b.
Qed.

(** Source for [aer_grid_index_order]: blueprint pk:reverse,
    construction of the grids. The right endpoint of each
    coordinate interval is excluded. *)
Lemma aer_grid_index_order (s y c : R) (i j : int) :
    0 < s ->
    s*(i%:~R+c) <= y -> y < s*(j%:~R+c)+s -> (i <= j)%Z.
Proof.
move=> sp left right.
rewrite leNgt; apply/negP=> smaller.
have integers : j%:~R+1 <= (i%:~R : R).
  by change ((j%:~R : R)+(1%Z)%:~R <= i%:~R); rewrite -intrD ler_int lezD1.
have bound := ler_wpM2l (ltW sp) (lerD integers (lexx c)).
have low : s*(j%:~R+c)+s <= y.
  rewrite -{2}[s]mulr1 -mulrDr addrAC.
  exact (le_trans bound left).
by move: right; rewrite ltNge low.
Qed.

(** Source for [aer_grid_unique]: blueprint pk:reverse,
    construction of the grids. Two cubes of the same
    generation that meet have the same indices. *)
Lemma aer_grid_unique (t : 'I_m -> int) k (i j : label) (x : Y) :
    aer_grid_cube t (k,i) x -> aer_grid_cube t (k,j) x -> i = j.
Proof.
move=> hi hj; apply/ffunP=> r.
have /andP[il ir] := hi r.
have /andP[jl jr] := hj r.
have pos := @aer_grid_side_positive R k.
by apply/eqP; rewrite eq_le; apply/andP; split;
   [exact (aer_grid_index_order pos il jr)|exact (aer_grid_index_order pos jl ir)].
Qed.
End GridSubdivision.
