(** Federer (1969), 4.1.29, p. 387: in the separation proof,
    a point u of the line segment from a to b satisfies
    |a-u|+|u-b|=|a-b|. Reuse the original segment metric
    identity from 2.2.7. No strict convexity or nonzero
    segment length is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric ConvexMetricSegment.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [norm_segment_split_distance]: the final equality
    in the displayed estimate of 4.1.29, p. 387. The parameter may
    be either endpoint and the two original points may coincide. *)
Lemma norm_segment_split_distance (R : realType) (V : lmodType R)
    (N : V -> R) (hN : is_real_norm N)
    (a b : real_norm_metric_space hN) (t : R) :
  0 <= t -> t <= 1 ->
  mdist a (metric_segment_point a b t) +
    mdist (metric_segment_point a b t) b = mdist a b.
Proof.
move=> ht0 ht1.
have hLeft := @metric_segment_distance R V N hN a b 0 t.
have hRight := @metric_segment_distance R V N hN a b t 1.
rewrite metric_segment_zero in hLeft.
rewrite metric_segment_one in hRight.
have hAbs : `|t-1| = 1-t.
  by rewrite ler0_norm ?subr_le0 // opprB.
have hUnit : t+(1-t)= 1 := subrKC t 1.
rewrite hLeft hRight sub0r normrN (ger0_norm ht0) hAbs
  -mulrDl hUnit mul1r real_norm_metric_distanceE.
exact: (@real_seminorm_subtract R V N hN.1 b a).
Qed.
