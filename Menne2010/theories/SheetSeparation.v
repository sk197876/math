(** Menne (2010), proof of Theorem 2.5(1), pp. 375–376.
    The atom of the first fibre nearest to a sufficiently close
    atom of the second fibre is the original atom. Hence the
    second point avoids the cone with the stated slope. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp lra
  classical_sets reals topology.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearbySheets.
Variables (R : realType) (V : metricType R) (Q : nat).
Local Notation Points := (menne_qpoint V Q).

Lemma menne_matching_coordinate_bound (a b : Q.-tuple V) (p : 'S_Q) i :
  mdist (tnth a i) (tnth b (p i)) <= menne_matching_length a b p.
Proof.
set d := mdist _ _.
rewrite -[d]ger0_norm; last exact: mdist_ge0.
rewrite -sqrtr_sqr.
apply: ler_wsqrtr.
rewrite /d /menne_matching_length (bigD1 i) //=.
rewrite lerDl; by apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.

Lemma menne_qpoint_support_match (A B : Points) y :
  menne_qpoint_support B y ->
  exists2 x, menne_qpoint_support A x &
    mdist x y <= menne_matching_distance A B.
Proof.
have [a <-] := menne_qpoint_tuple_exists A.
have [b <-] := menne_qpoint_tuple_exists B.
move/menne_qpoint_supportE/tnthP=> [j ->].
pose p := menne_optimal_matching a b.
exists (tnth a (p^-1%g j)).
- by apply/menne_qpoint_supportE; exact: mem_tnth.
- rewrite menne_matching_distanceE /menne_tuple_distance -/p.
  by have := menne_matching_coordinate_bound a b p (p^-1%g j);
    rewrite permKV.
Qed.

Lemma menne_qpoint_support_local_gap (A B : Points) (x y : V) r :
  (forall z, menne_qpoint_support A z -> z != x -> r + r <= mdist x z) ->
  menne_qpoint_support B y -> mdist x y < r ->
  mdist x y <= menne_matching_distance A B.
Proof.
move=> gap hy near_xy.
have [z hz matching_bound] := menne_qpoint_support_match A hy.
have [<-|distinct] := eqVneq z x; first exact: matching_bound.
have tri := metric_triangle x y z.
have separated := le_trans (gap z hz distinct) tri.
rewrite (metric_sym y z) in separated.
have le_nearest : mdist x y <= mdist z y by lra.
exact: le_trans le_nearest matching_bound.
Qed.

Lemma menne_qpoint_separation_radius (A : Points) (x : V) :
  exists2 r, 0 < r &
    forall y, menne_qpoint_support A y -> y != x -> r + r <= mdist x y.
Proof.
have [a <-] := menne_qpoint_tuple_exists A.
pose distinct i := tnth a i != x.
case: (pickP distinct)=> [i hi|none].
- case: (@real_arg_minP R _ i distinct
      (fun j => mdist x (tnth a j)) hi (fun j _ => num_real _))
    => j hj minimal.
  have positive : 0 < mdist x (tnth a j).
    by rewrite metric_sym mdist_gt0.
  exists (mdist x (tnth a j) / 2); first by rewrite divr_gt0.
  move=> y /menne_qpoint_supportE/tnthP [k ->] hy.
  by rewrite -splitr; exact: minimal k hy.
- exists 1; first exact: ltr01.
  move=> y /menne_qpoint_supportE/tnthP [k ->] hy.
  have impossible : (tnth a k != x) = false := none k.
  by move: hy; rewrite impossible.
Qed.

Theorem menne_qvalued_graph_local_slope (X : metricType R)
    (D : set X) (f : X -> Points) (L : R) :
  (forall z w, D z -> D w ->
    menne_matching_distance (f z) (f w) <= L * mdist z w) ->
  forall z x, menne_qvalued_graph D f (z, x) ->
  exists2 r, 0 < r &
    forall w y, menne_qvalued_graph D f (w, y) -> mdist x y < r ->
      mdist x y <= L * mdist z w.
Proof.
move=> lip z x [hz _].
have [r hr gap] := menne_qpoint_separation_radius (f z) x.
exists r=> // w y [hw hy] near_xy.
exact: le_trans (menne_qpoint_support_local_gap gap hy near_xy)
  (lip z w hz hw).
Qed.

End NearbySheets.
