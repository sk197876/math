(** Giusti (2003), Lemma 2.3, (2.28), p. 58.
    Fill an open part of the root cube with the first dyadic cells
    contained in it. The stopped cells are disjoint and cover that part. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundStopping
  CalderonZygmundCubeRadius.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenPartition.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation IC := [the countType of I].
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Variable U : set E.
Local Notation C := (giusti_calderon_zygmund_cube corner side).
Local Notation Q := (giusti_calderon_zygmund_domain corner side).
Local Notation parent := (@giusti_calderon_zygmund_parent n).

Definition giusti_jn_open_cell_score k (i : I) : R :=
  if k is _.+1 then if pselect (C k i `<=` U /\ exists x, C k i x) then 2 else 1
  else 1.
Local Notation score := giusti_jn_open_cell_score.
Local Notation marked := (@giusti_calderon_zygmund_final R IC parent score 1).
Local Notation selected := (@giusti_calderon_zygmund_selected R IC parent score 1).

Lemma giusti_jn_open_cell_score_bound k i : 1 <= score k i <= 2.
Proof.
case: k=> [|k]; first by rewrite /score lexx ler1n.
rewrite /score.
case: (pselect (C k.+1 i `<=` U /\ exists x, C k.+1 i x))=> h.
- by rewrite ler1n lexx.
by rewrite lexx ler1n.
Qed.

Theorem giusti_2_3_open_dyadic_partition : open U ->
  countable selected /\
  (forall i, selected i -> C i.1 i.2 `<=` U /\ exists x, C i.1 i.2 x) /\
  (forall i j x, selected i -> selected j -> C i.1 i.2 x -> C j.1 j.2 x -> i = j) /\
  Q `&` U `<=` \bigcup_(i in selected) C i.1 i.2.
Proof.
move=> hOpen.
split; first exact: countableP.
split.
- case=> [k i]; change (is_true (marked k i) -> C k i `<=` U /\ exists x, C k i x).
  case: k=> [|k] //= /andP [hMarked _].
  by case: pselect hMarked=> // hBad; rewrite ltxx.
have hChild k i : score k.+1 i <= 2 * score k (parent k i).
  apply: le_trans (andP (giusti_jn_open_cell_score_bound k.+1 i)).2 _.
  rewrite -[leLHS]mulr1.
  exact: (@ler_wpM2l R 2 ltac:(by rewrite ler0n) _ _ (andP (giusti_jn_open_cell_score_bound k (parent k i))).1).
split.
- move=> [k i] [j l] x.
  apply: (@giusti_2_10_final_disjoint R E IC C parent
    (@giusti_calderon_zygmund_cube_parent R n corner side hSide)
    (@giusti_calderon_zygmund_cube_disjoint R n corner side hSide)
    score 1 2 ltac:(by rewrite ler0n) hChild k j i l x).
move=> x [hx hU].
have [r hr hBall] := (proj1 (metricType_numDomainType.nbhs_mdistP x U)) (hOpen x hU).
have [K hK] := @giusti_2_10_cube_radius_small R n side r hr.
have [i hi] := @giusti_calderon_zygmund_cube_cover R n corner side hSide K.+1 x hx.
have hSub : C K.+1 i `<=` U.
  move=> z hz; apply: hBall.
  have hDist := @giusti_2_10_cube_radius_contains R n corner side hSide K.+1 i x hi z hz.
  exact: le_lt_trans hDist (hK K.+1 (leqnSn K)).
apply: (@giusti_2_10_final_cover_first R E IC C parent
    (@giusti_calderon_zygmund_cube_parent R n corner side hSide) score 1
    (fun j => lexx (score 0 j)) K.+1 i x hi).
rewrite /= negb_and.
apply/orP; left.
case: pselect=> [h|h]; first by rewrite -ltNge ltr1n.
exfalso; apply: h; split=> //.
by exists x.
Qed.
End OpenPartition.
