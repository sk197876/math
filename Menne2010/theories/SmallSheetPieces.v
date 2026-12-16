(** Menne (2010), proof of Theorem 2.5(1), p. 375.
    The local cone bound is made uniform on E_j. The small closed
    covering sets in the proof of Federer 3.3.5 give graph pieces.
    Closing each piece preserves its slope bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra
  classical_sets cardinality reals topology.
From Federer Require Import MetricProductBackground MetricProductSeparability
  MetricClosedSmallCover ExtendedRealReciprocalBounds PartialFunctionUP
  PartialMetricLipschitz
  PartialLipschitzClosedRelation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallPieces.
Variables (R : realType) (X Y : metricType R).
Local Notation P := [the metricType R of metric_product X Y].
Variable E : set P.
Variable L : R.
Hypothesis nonnegative_L : 0 <= L.

Theorem menne_closed_small_sheet_pieces :
  (exists DX : set X, countable DX /\ dense DX) ->
  (exists DY : set Y, countable DY /\ dense DY) ->
  closed E ->
  (forall z, E z -> exists2 r, 0 < r &
    forall w, E w -> mdist z w < r -> mdist z.2 w.2 <= L * mdist z.1 w.1) ->
  exists H : nat -> nat -> set P,
    (forall j k, closed (H j k) /\ H j k `<=` E /\
      forall z w, H j k z -> H j k w -> mdist z.2 w.2 <= L * mdist z.1 w.1) /\
    E = \bigcup_j \bigcup_k H j k.
Proof.
move=> sep_X sep_Y closed_E local_slope.
have [D [count_D dense_D]] := separable_metric_product sep_X sep_Y.
pose r j := (j.+1%:R : R)^-1.
have positive_r j : 0 < r j by rewrite /r invr_gt0 ltr0n.
have small_r j : r j / 2 < r j.
  have h := positive_r j.
  rewrite ltr_pdivrMr ?ltr0n //; lra.
have small_cover j : exists F : nat -> set P,
    (forall k, closed (F k) /\ F k `<=` setT /\
      forall x y, F k x -> F k y -> mdist x y <= r j / 2) /\
    setT = \bigcup_k F k.
  exact: (@separable_closed_small_cover_allow_empty R P D setT (r j / 2)
    count_D dense_D closedT (divr_gt0 (positive_r j) (ltr0n R 2))).
pose F j := sval (cid (small_cover j)).
have F_laws j := svalP (cid (small_cover j)).
pose E_j j : set P := [set z | E z /\
  forall w, E w -> mdist z w < r j -> mdist z.2 w.2 <= L * mdist z.1 w.1].
pose S j k := E_j j `&` F j k.
pose H j k := closure (S j k).
have slope_S j k z w : S j k z -> S j k w ->
    mdist z.2 w.2 <= L * mdist z.1 w.1.
  move=> [[_ slope_z] zF] [[wE _] wF].
  have small : mdist z w < r j :=
    le_lt_trans (((F_laws j).1 k).2.2 z w zF wF) (small_r j).
  exact: (@slope_z w wE small).
have subset_H j k : H j k `<=` E.
  have sub : S j k `<=` E by move=> w [[hw _] _].
  move=> z hz.
  have hz' := @closureS (P : topologicalType) (S j k) E sub z hz.
  exact: closed_E hz'.
have slope_H j k z w : H j k z -> H j k w ->
    mdist z.2 w.2 <= L * mdist z.1 w.1.
  have single x y v : S j k (x, y) -> S j k (x, v) -> y = v.
    move=> hy hv; apply: mdist_positivity; apply/eqP.
    have h := slope_S j k (x, y) (x, v) hy hv.
    by rewrite eq_le mdist_ge0 andbT; move: h; rewrite /= mdistxx mulr0.
  pose Pjk := @Build_partial_function X Y (fun x y => S j k (x, y)) single.
  have hP : is_partial_metric_lipschitz_bound Pjk L.
    by split=> // x y a b; exact: (slope_S j k (x, a) (y, b)).
  have graph_eq : [set p : X * Y | partial_function_graph Pjk p.1 p.2] = S j k.
    apply/seteqP; split; by move=> [x y].
  move=> hz hw.
  apply: (@partial_lipschitz_graph_closure_bound R X Y Pjk L hP z w);
    by rewrite graph_eq.
exists H; split.
- move=> j k; split; first exact: closed_closure.
  by split; [exact: subset_H j k | exact: slope_H j k].
- apply/seteqP; split=> z.
  + move=> hz.
    have [d hd hsl] := local_slope z hz.
    have [j e_lt] := positive_reciprocal_nat_small hd.
    have belongs : E_j j z.
      split=> // w hw hzw; exact: hsl w hw (lt_trans hzw e_lt).
    have in_cover : (\bigcup_k F j k) z by rewrite -(F_laws j).2.
    have [k _ hzF] := in_cover.
    exists j=> //; exists k=> //.
    by apply: subset_closure; split.
  + move=> [j _ [k _ hz]]; exact: subset_H hz.
Qed.
End SmallPieces.
