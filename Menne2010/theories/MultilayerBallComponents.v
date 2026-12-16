(** Menne (2010), proof of Lemma 3.6, p. 382. A component of
    the union of unit balls lies in a bounded ball around a centre
    in that component. A simple path in the finite graph of centres
    bounds the distance from the representative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerBallComponents.
Variables (R : realType) (X : metricType R) (F : {fset X}).
Local Notation B x := (@metric_open_ball R X x 1).
Definition menne_unit_ball_edge (i j : F) : bool := mdist (val i) (val j) < 2.
Definition menne_unit_ball_root := @fingraph.root F menne_unit_ball_edge.

Lemma menne_unit_ball_connect_symmetric : symmetric (connect menne_unit_ball_edge).
Proof.
apply: sym_connect_sym.
by move=> i j; rewrite /menne_unit_ball_edge metric_sym.
Qed.

Lemma menne_3_6_unit_ball_component_radius (i j : F) :
  connect menne_unit_ball_edge i j -> mdist (val i) (val j) <= 2*(#|`F|%:R : R).
Proof.
have distance_path x p : path menne_unit_ball_edge x p ->
    mdist (val x) (val (last x p)) <= 2*((size p)%:R : R).
  elim: p x=> [|y p ih] x /=; first by rewrite mdistxx mulr0.
  move=> /andP[edge rest].
  have near : mdist (val x) (val y) < 2 := edge.
  have tail := ih y rest.
  have triangle := metric_triangle (val x) (val y) (val (last y p)).
  change (mdist (val x) (val (last y p)) <= 2*((size p).+1%:R : R)).
  rewrite -(natr1 (size p)) mulrDr mulr1; lra.
move=> /connectP[p path_p ->].
have [q path_q unique _] := shortenP path_p.
have lengths : (size q <= #|`F|)%N.
  have bound : (size (i::q) <= #|`F|)%N.
    rewrite -(elimT card_uniqP unique) cardfE.
    exact: max_card.
  exact: leq_trans (leqnSn _) bound.
apply: le_trans (distance_path _ _ path_q) _.
by rewrite ler_pM2l ?ltr0n // ler_nat.
Qed.

Lemma menne_3_6_unit_ball_root_radius (i : F) :
  mdist (val (menne_unit_ball_root i)) (val i) <= 2*(#|`F|%:R : R).
Proof.
rewrite metric_sym; exact: menne_3_6_unit_ball_component_radius (connect_root _ _).
Qed.

Lemma menne_3_6_distinct_unit_ball_components (i j : F) :
  menne_unit_ball_root i <> menne_unit_ball_root j -> B (val i) `&` B (val j) = set0.
Proof.
move=> different; apply/seteqP; split=> z; last by [].
move=> [near_i near_j].
have triangle := metric_triangle (val i) z (val j).
rewrite (metric_sym z (val j)) in triangle.
change (is_true (mdist (val i) z < 1)) in near_i.
change (is_true (mdist (val j) z < 1)) in near_j.
have edge : menne_unit_ball_edge i j by rewrite /menne_unit_ball_edge; lra.
apply: different.
exact: (elimT (@fingraph.rootP F menne_unit_ball_edge menne_unit_ball_connect_symmetric i j) (connect1 edge)).
Qed.

End MultilayerBallComponents.
