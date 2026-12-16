(** Menne (2012), proof of 5.7(7), p. 31.
    Extend the coarea bound from Borel base sets
    to arbitrary subsets using Borel covers of
    the three measures on its right-hand side. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic BorelRegularMeasureUP
  TopologicalBorel BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_defect_coarea_borel_extension (R : realType) (Y : topologicalType)
    (mu bad full short : set Y -> \bar R) (Q : nat) :
  is_measure mu -> is_measure bad -> is_measure full -> is_measure short ->
  is_borel_regular_measure bad -> is_borel_regular_measure full ->
  is_borel_regular_measure short ->
  (forall W, borel_set W ->
    (mu W <= bad W + ((Q%:R : R)%:E) * full W + ((Q.-1%:R : R)%:E) * short W)%E) ->
  forall W, (mu W <= bad W + ((Q%:R : R)%:E) * full W + ((Q.-1%:R : R)%:E) * short W)%E.
Proof.
move=> measure_mu measure_bad measure_full measure_short regular_bad regular_full
  regular_short borel_bound W.
have [B [inside_B [borel_B eq_bad]]] := borel_regular_cover regular_bad W.
have [F [inside_F [borel_F eq_full]]] := borel_regular_cover regular_full W.
have [S [inside_S [borel_S eq_short]]] := borel_regular_cover regular_short W.
pose U := B `&` (F `&` S).
have borel_U : borel_set U.
  by apply: (borel_family_binary_intersection (borel_sets_family Y) borel_B);
    exact: (borel_family_binary_intersection (borel_sets_family Y) borel_F borel_S).
have WU : W `<=` U.
  by move=> y hy; split; first exact: inside_B hy; split; [exact: inside_F hy | exact: inside_S hy].
have EU_bad : (bad U <= bad W)%E.
  rewrite eq_bad; by apply: (measure_mono measure_bad)=> y [hy _].
have EU_full : (full U <= full W)%E.
  rewrite eq_full; by apply: (measure_mono measure_full)=> y [_ [hy _]].
have EU_short : (short U <= short W)%E.
  rewrite eq_short; by apply: (measure_mono measure_short)=> y [_ [_ hy]].
apply: le_trans (measure_mono measure_mu WU) (le_trans (borel_bound U borel_U) _).
apply: leeD (leeD EU_bad _) _.
- by apply: lee_wpmul2l EU_full; rewrite lee_fin ler0n.
- by apply: lee_wpmul2l EU_short; rewrite lee_fin ler0n.
Qed.
