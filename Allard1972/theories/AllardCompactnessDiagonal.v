(** Allard (1972), proof of 6.4, p. 458.
    For each dilation in a tangent sequence, select a sufficiently
    late integral approximant and a sufficiently close good centre.
    The centre and index are chosen in the same step, since the
    first-variation estimate must hold for that approximant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals ereal topology sequences.
From Federer Require Import MeasureUP RadonMeasureUP MetricSubsetBackground.
From Allard Require Import AllardRadonMeasures AllardWeakTopology AllardCountableDense AllardWeakMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessDiagonal.
Variables (R : realType) (X : metricType R) (Q : set X) (Y : Type).
Local Notation WS := (allard_weak_space R X).
Variables (C : WS) (W_ : nat -> WS) (Z : nat -> nat -> Y -> WS).
Variable good : nat -> nat -> Y -> Prop.

Theorem allard_6_4_diagonal :
  countable Q -> dense Q -> locally_compact [set: X] ->
  is_allard_radon_measure C -> W_ @ \oo --> C ->
  (forall l i y, good l i y -> is_allard_radon_measure (Z l i y)) ->
  (forall l O, nbhs (W_ l) O -> exists i y, good l i y /\ O (Z l i y)) ->
  exists (j : nat -> nat) (a : nat -> Y), (forall l, good l (j l) (a l)) /\
    (fun l => Z l (j l) (a l)) @ \oo --> C.
Proof.
move=> countable_Q dense_Q locally_compact_X radon_C weak_W radon_Z select.
have [b [D [f [f_compact b_D b_range approx enumerate]]]] :=
  @new_countable_dense_enumeration R X Q countable_Q dense_Q locally_compact_X.
pose dist := @allard_weak_metric R X f.
pose radius l : R := (l.+1%:R)^-1.
have radius0 l : 0 < radius l by rewrite /radius invr_gt0 ltr0Sn.
have select_near l : exists p : nat * Y, good l p.1 p.2 /\ dist (W_ l) (Z l p.1 p.2) < radius l.
  have [O near_O in_O] := @allard_weak_metric_nbhs R X D f f_compact enumerate (W_ l) (radius l) (radius0 l).
  have [i [y [good_i_y inside]]] := select l O near_O.
  by exists (i,y); split=> //; exact: in_O (Z l i y) inside.
have [p hp] := choice select_near.
exists (fun l => (p l).1), (fun l => (p l).2); split; first by move=> l; exact: (hp l).1.
move=> O near_O.
have [e e0 inside] := @allard_weak_metric_ball R X Q countable_Q dense_Q locally_compact_X
  b D f f_compact b_D b_range approx enumerate C O radon_C near_O.
have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have [D0 near_D0 inside_D0] := @allard_weak_metric_nbhs R X D f f_compact enumerate C (e/2) half0.
have [N _ hN] := weak_W _ near_D0.
have [L hL] := allard_tent_radius_small half0.
exists (maxn N L)=> // l /=; rewrite geq_max=> /andP [Nl Ll].
apply: inside; first exact: radon_Z (hp l).1.
have first_close := inside_D0 (W_ l) (hN l Nl).
have radius_small : radius l <= e/2.
  apply: le_trans _ hL; rewrite /radius /allard_tent_radius lef_pV2 ?posrE ?ltr0Sn //.
  by rewrite ler_nat.
have second_close := lt_le_trans (hp l).2 radius_small.
change (dist C (Z l (p l).1 (p l).2) < e).
have triangle := @allard_weak_metric_triangle R X f C (Z l (p l).1 (p l).2) (W_ l).
apply: le_lt_trans triangle _.
by rewrite [e in ltRHS]splitr; exact: ltrD first_close second_close.
Qed.

End CompactnessDiagonal.
