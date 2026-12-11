(** Giusti (2003), Theorem 2.10, p. 54.
    At every point of a dyadic cube, a shrinking centered ball contains
    the cube and has mass at a fixed ratio to the cube's mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls EuclideanCubeRadius EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume GeometricPowerBounds.
From Giusti2003 Require Import CalderonZygmundCubes.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellRadius.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable corner : R_n R n.
Variable side : R.
Hypothesis hSide : 0 < side.
Local Notation w := (giusti_calderon_zygmund_side side).
Local Notation C := (giusti_calderon_zygmund_cube corner side).

Definition giusti_2_10_cube_radius_factor : R := Num.sqrt n%:R+1.
Definition giusti_2_10_cube_radius k := giusti_2_10_cube_radius_factor*w k.
Definition giusti_2_10_cube_ball_ratio : R :=
  euclidean_unit_ball_volume R n * giusti_2_10_cube_radius_factor^+n.

Lemma giusti_2_10_cube_radius_factor_positive : 0 < giusti_2_10_cube_radius_factor.
Proof.
apply: lt_le_trans ltr01 _.
by rewrite /giusti_2_10_cube_radius_factor addrC lerDl sqrtr_ge0.
Qed.

Lemma giusti_2_10_cube_radius_positive k : 0 < giusti_2_10_cube_radius k.
Proof.
exact: (mulr_gt0 giusti_2_10_cube_radius_factor_positive
  (giusti_calderon_zygmund_side_positive hSide k)).
Qed.

Lemma giusti_2_10_cube_ball_ratio_positive : 0 < giusti_2_10_cube_ball_ratio.
Proof.
apply: mulr_gt0.
- exact: (euclidean_unit_ball_volumeE R n).2.
exact: (exprn_gt0 n giusti_2_10_cube_radius_factor_positive).
Qed.

Lemma giusti_2_10_cube_radius_contains k (i : I) (x : E) :
  C k i x -> C k i `<=` metric_closed_ball x (giusti_2_10_cube_radius k).
Proof.
move=> [_ hX] y [_ hY].
have hw := giusti_calderon_zygmund_side_positive hSide k.
rewrite /metric_closed_ball /= inner_metric_distanceE.
have hDiff j : `|(x-y) j| <= w k.
  have /andP [hx0 hx1] := hX j.
  have /andP [hy0 hy1] := hY j.
  have e : corner j+(i j).+1%:R*w k = corner j+(i j)%:R*w k+w k.
    rewrite -[in ((i j).+1%:R : R)]addn1 natrD mulrDl mul1r.
    ring.
  rewrite e in hx1 hy1.
  rewrite !ffunE ler_norml; apply/andP; split; lra.
have hSqrt := @euclidean_coordinate_cube_norm_bound R n (x-y) (w k) (ltW hw) hDiff.
apply: le_trans hSqrt _.
by rewrite /giusti_2_10_cube_radius /giusti_2_10_cube_radius_factor ler_pM2r // lerDl.
Qed.

Lemma giusti_2_10_cube_radius_small (d : R) :
  0 < d -> exists K : nat, forall k, (K <= k)%N -> giusti_2_10_cube_radius k < d.
Proof.
move=> hd.
have h2 : (1:R) < 2 by rewrite ltr1n.
pose B := giusti_2_10_cube_radius_factor*side.
have [K hK] := @geometric_powers_unbounded R 2 (B/d) h2.
exists K=> k hk.
have hPow : (2:R)^+K <= (2:R)^+k by rewrite ler_eXn2l.
have hBound := lt_le_trans hK hPow.
have hP : (0:R) < (2:R)^+k by apply: exprn_gt0; rewrite ltr0n.
rewrite /giusti_2_10_cube_radius /giusti_calderon_zygmund_side mulrA natrX.
change (B/(2:R)^+k < d).
rewrite ltr_pdivrMr // [d*_]mulrC.
by move: hBound; rewrite ltr_pdivrMr.
Qed.

Lemma giusti_2_10_cube_ball_volume k (x : E) :
  Leb (metric_closed_ball x (giusti_2_10_cube_radius k)) =
    (giusti_2_10_cube_ball_ratio*(w k)^+n)%:E.
Proof.
rewrite (@euclidean_closed_ball_normalized_volume R n x (giusti_2_10_cube_radius k))
  ?ltW ?giusti_2_10_cube_radius_positive //.
by rewrite /giusti_2_10_cube_radius /giusti_2_10_cube_ball_ratio exprMn mulrA.
Qed.
End CellRadius.
