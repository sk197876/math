(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    The open neighborhoods of the directions admit a finite
    subcover. Take the smallest sampling radius and largest
    coefficient bound of the selected neighborhoods. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm CompactFiniteCover CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformSamplingBalls.
Variables (R : realType) (n d : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation C := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation dot := (@euclidean_inner_product R d).
Local Notation ball := (@metric_open_ball R X).
Variables (K : set X) (lens : X -> set X) (row : X -> C).
Variables (V : X -> set X) (points : X -> 'I_d -> X) (radius bound : X -> R).

Theorem isakov_lemma_1_uniform_sampling_balls :
  compact K ->
  (forall e, K e -> open (V e) /\ V e e /\ 0 < radius e /\ 0 < bound e) ->
  (forall e i j, K e -> V e i -> ball (points e j) (radius e) `<=` lens i) ->
  (forall e, K e -> forall ys : 'I_d -> X,
    (forall j, ball (points e j) (radius e) (ys j)) ->
    forall c B, 0 <= B -> (forall j, `|dot c (row (ys j))| <= B) -> N c <= bound e * B) ->
  exists r M : R, 0 < r /\ 0 < M /\ forall i, K i ->
    exists centers : 'I_d -> X,
      (forall j, ball (centers j) r `<=` lens i) /\
      forall ys : 'I_d -> X, (forall j, ball (centers j) r (ys j)) ->
        forall c B, 0 <= B -> (forall j, `|dot c (row (ys j))| <= B) -> N c <= M*B.
Proof.
move=> compact_K local ball_inside estimates.
have cover : K `<=` \bigcup_(e in K) V e.
  by move=> e Ke; exists e=> //; exact: (local e Ke).2.1.
have [F F_K finite_cover] := @compact_open_finite_cover X X K V K compact_K
  (fun e Ke => (local e Ke).1) cover.
have K_F (e : F) : K (val e) := set_mem (F_K _ (valP e)).
pose r := \big[Order.min/1]_(e : F) radius (val e).
pose M := \big[Order.max/1]_(e : F) bound (val e).
have radius0 : 0 < r.
  rewrite /r; apply: (big_ind (fun a : R => 0 < a)).
  - exact: ltr01.
  - by move=> a b a0 b0; rewrite lt_min a0 b0.
  - by move=> e _; exact: (local _ (K_F e)).2.2.1.
have bound0 : 0 < M.
  rewrite /M; apply: (big_ind (fun a : R => 0 < a)).
  - exact: ltr01.
  - by move=> a b a0 b0; rewrite lt_max a0.
  - by move=> e _; exact: (local _ (K_F e)).2.2.2.
exists r, M; split=> //; split=> // i Ki.
have [e eF near] := finite_cover i Ki.
have Ke := set_mem (F_K _ eF).
have le_radius : r <= radius e := bigmin_le 1 [` eF]%fset (fun e : F => radius (val e)).
have le_bound : bound e <= M := le_bigmax 1 (fun e : F => bound (val e)) [` eF]%fset.
have balls j : ball (points e j) r `<=` ball (points e j) (radius e).
  by move=> z close; exact: lt_le_trans close le_radius.
exists (points e); split.
- by move=> j z close; apply: (ball_inside e i j Ke near); exact: (balls j z close).
- move=> ys in_balls c B B0 values.
  apply: le_trans (estimates e Ke ys (fun j => balls j _ (in_balls j)) c B B0 values) _.
  exact (@ler_wpM2r R B B0 (bound e) M le_bound).
Qed.

End UniformSamplingBalls.
