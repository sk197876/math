(** OpenAI (2026), Lemma 6.2. A shifted cube containing the given ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds
  MetricSubsetBackground CoveringFamilyUP.
From HytonenKairema2012 Require Import AdjacentGridCover.
From OpenAI2026aer Require Import GridScale GridShifts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridCover.
Variable R : realType.
Variable m : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation cube := (@aer_grid_cube R m).
Local Notation side := (@aer_grid_side R).
Local Notation shifts := ({ffun 'I_m -> 'I_3}).
Local Notation shift := (@aer_grid_shift m).

(** Source for [aer_grid_cover]: Hytönen–Kairema (2012), p. 2,
    and blueprint eq:pk:cube-range. Apply the covering to the
    ball of twice the radius. The smaller closed ball lies
    in the interior of the cube. *)
Theorem aer_grid_cover (x : Y) (r : R) :
    0 < r -> 40* r < 1 ->
    exists (t : shifts) (a : nat * label),
      [ /\ 16* r < side a.1 <= 40* r,
        metric_closed_ball x (2* r) `<=` cube (shift t) a &
        metric_closed_ball x r `<=` interior (cube (shift t) a) ].
Proof.
move=> rp small.
have [k [j [v [/andP[lo hi] range inside]]]] :=
  hk_adjacent_grids_cover x (mulr_gt0 (ltr0n R 2) rp).
have bound : (2:R)^(-k) < 1 by lra.
have [h eqn] := aer_grid_depth bound; subst k.
have [t et] := aer_grid_shifts range; subst v.
rewrite -exprnN in lo hi inside.
pose w : label := [ffun i => j i].
have hs := @aer_grid_side_positive R h.
have inc : metric_closed_ball x (2* r) `<=` cube (shift t) (h,w).
  move=> y hy i.
  have /andP[a b] := inside y hy i.
  have parity : (if odd `|h%:Z|%N then (-1:R) else 1) =
    (if ~~ odd h then 1 else -1) by rewrite absz_nat; case: odd.
  rewrite parity in a b.
  rewrite /aer_grid_side in hs.
  rewrite /w ffunE /aer_grid_side /=.
  have nn := ltW (divr_gt0 hs (ltr0n R 20)).
  apply/andP; split.
  + by apply: le_trans _ (ltW a); rewrite lerDl.
  by apply: lt_le_trans b _; rewrite lerBlDr lerDl.
exists t,(h,w); split=> //.
- change (16* r < 2 ^- h <= 40* r); by apply/andP; split; lra.
have incl : metric_open_ball x (2* r) `<=` cube (shift t) (h,w)
  by move=> y hy; exact (inc y (ltW hy)).
move=> y hy.
have near : metric_open_ball x (2* r) y := le_lt_trans hy (ltac:(by lra) : r < 2* r).
exact (filterS incl (open_nbhs_nbhs (conj (metric_open_ball_open x _) near))).
Qed.
End GridCover.
