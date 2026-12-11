(** Giusti (2003), Theorem 2.10, p. 54.
    Follow the dyadic subdivision, keep the first cube with average
    strictly above the level, and bound its average by the parent bound.
    The geometric and differentiation hypotheses describe the cube family
    used in the theorem. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Stopping.
Variables (R : realType) (X : choiceType) (I : countType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable domain : set X.
Variable cube : nat -> I -> set X.
Variable parent : nat -> I -> I.
Hypotheses
  (hWithin : forall k i, cube k i `<=` domain)
  (hParent : forall k i, cube k.+1 i `<=` cube k (parent k i))
  (hDisjoint : forall k i j x, cube k i x -> cube k j x -> i = j)
  (hCover : forall k x, domain x -> exists i, cube k i x).
Variable average : nat -> I -> R.
Variables level ratio : R.
Hypotheses
  (hRoot : forall i, average 0%N i <= level)
  (hRatio : 0 <= ratio)
  (hChild : forall k i, average k.+1 i <= ratio * average k (parent k i)).

Fixpoint giusti_calderon_zygmund_unstopped (k : nat) (i : I) : bool :=
  (average k i <= level) &&
    if k is n.+1 then giusti_calderon_zygmund_unstopped n (parent n i) else true.

Definition giusti_calderon_zygmund_final (k : nat) (i : I) : bool :=
  if k is n.+1 then (level < average k i) &&
    giusti_calderon_zygmund_unstopped n (parent n i) else false.

Definition giusti_calderon_zygmund_selected :=
  [set node : nat*I | giusti_calderon_zygmund_final node.1 node.2].

Definition giusti_calderon_zygmund_union :=
  \bigcup_(node in giusti_calderon_zygmund_selected) (cube node.1 node.2).

Lemma giusti_calderon_zygmund_unstopped_average k i :
  giusti_calderon_zygmund_unstopped k i -> average k i <= level.
Proof. by case: k=> [|k] /= /andP [h _]. Qed.

Lemma giusti_2_10_final_average (k : nat) (i : I) :
  giusti_calderon_zygmund_final k i ->
  level < average k i <= ratio*level.
Proof.
case: k=> // k /= /andP [hhi hBefore].
apply/andP; split=> //.
have hPrev := giusti_calderon_zygmund_unstopped_average hBefore.
exact: le_trans (hChild k i) (@ler_wpM2l R ratio hRatio _ _ hPrev).
Qed.

Lemma giusti_2_10_unstopped_in_ancestors k i j :
  (j <= k)%N -> giusti_calderon_zygmund_unstopped k i ->
  exists h, cube k i `<=` cube j h /\ giusti_calderon_zygmund_unstopped j h.
Proof.
elim: k i=> [|k IH] i hj hGood.
- have -> : j = 0%N by apply/eqP; rewrite -leqn0.
  by exists i; split.
have [->|hjN] := eqVneq j k.+1; first by exists i; split.
have hPrev : (j <= k)%N.
  by move: hj; rewrite leq_eqVlt (negPf hjN) /= ltnS.
move/andP: hGood=> [_ hGood].
have [h [hIn hUnstopped]] := IH (parent k i) hPrev hGood.
exists h; split=> // x hx.
exact: (@hIn x (@hParent k i x hx)).
Qed.

Lemma giusti_2_10_final_disjoint (k j : nat) (i l : I) (x : X) :
  giusti_calderon_zygmund_final k i -> giusti_calderon_zygmund_final j l ->
  cube k i x -> cube j l x -> (k,i) = (j,l).
Proof.
move=> hk hj hki hjl.
have notEarlier n m a b :
    (n < m)%N -> giusti_calderon_zygmund_final n a -> giusti_calderon_zygmund_final m b ->
    cube n a x -> cube m b x -> False.
  case: m=> // m hnm hn /= /andP [_ hPrev] hna hmb.
  have [c [hIn hGood]] := @giusti_2_10_unstopped_in_ancestors
    m (parent m b) n hnm hPrev.
  have hnc := @hIn x (@hParent m b x hmb).
  have e := @hDisjoint n a c x hna hnc.
  have /andP [hLow _] := (giusti_2_10_final_average hn).
  have hHigh := giusti_calderon_zygmund_unstopped_average hGood.
  rewrite e in hLow.
  by move: (lt_le_trans hLow hHigh); rewrite ltxx.
case: (ltngtP k j)=> [h|h|e].
- exact: False_ind _ (notEarlier _ _ _ _ h hk hj hki hjl).
- exact: False_ind _ (notEarlier _ _ _ _ h hj hk hjl hki).
move: hjl; rewrite -e=> hjl.
by rewrite (@hDisjoint k i l x hki hjl) e.
Qed.

Lemma giusti_2_10_final_cover_first k i x :
  cube k i x -> ~~ giusti_calderon_zygmund_unstopped k i ->
  giusti_calderon_zygmund_union x.
Proof.
elim: k i=> [|k IH] i hX.
- by rewrite /= hRoot.
rewrite /= negb_and=> /orP [hOver|hBefore].
- case hGood : (giusti_calderon_zygmund_unstopped k (parent k i)).
  + exists (k.+1,i); last exact hX.
    by rewrite /giusti_calderon_zygmund_selected /= hGood andbT ltNge.
  exact: (IH _ (hParent hX) (negbT hGood)).
exact: (IH _ (hParent hX) hBefore).
Qed.

Theorem giusti_2_10_outside_final_average_le (g : X -> R) :
  measure_almost_everywhere mu
    [set x | domain x -> forall eps, 0 < eps -> exists K : nat,
      forall k i, (K <= k)%N -> cube k i x -> `|average k i-g x| < eps] ->
  measure_almost_everywhere mu [set x |
    domain x -> ~ giusti_calderon_zygmund_union x -> g x <= level].
Proof.
move=> hDiff.
apply: (measure_almost_everywhere_mono hMu _ hDiff)=> x hx hDom hout.
case: (leP (g x) level)=> // hAbove.
have hPos : 0 < g x-level by rewrite subr_gt0.
have [k hk] := hx hDom _ hPos.
have [i hi] := hCover k hDom.
have hNear := hk k i (leqnn k) hi.
have hHi : level < average k i.
  have hB := ltr_distlCBl hNear.
  by rewrite opprB addrCA subrr addr0 in hB.
apply: False_ind; apply: hout.
apply: (giusti_2_10_final_cover_first hi).
apply/negP=> hGood.
have hLow := giusti_calderon_zygmund_unstopped_average hGood.
by move: (lt_le_trans hHi hLow); rewrite ltxx.
Qed.
Theorem giusti_2_10_tree_decomposition (g : X -> R) :
  measure_almost_everywhere mu
    [set x | domain x -> forall eps, 0 < eps -> exists K : nat,
      forall k i, (K <= k)%N -> cube k i x -> `|average k i-g x| < eps] ->
  exists finals : set (nat*I),
    countable finals /\
    (forall node, finals node -> cube node.1 node.2 `<=` domain /\
      level < average node.1 node.2 <= ratio*level) /\
    (forall i j x, finals i -> finals j -> cube i.1 i.2 x -> cube j.1 j.2 x -> i = j) /\
    measure_almost_everywhere mu
      [set x | domain x -> ~ (\bigcup_(node in finals) (cube node.1 node.2)) x -> g x <= level].
Proof.
move=> hDiff; exists giusti_calderon_zygmund_selected.
split; first exact: countableP.
split.
- move=> [k i] hF; split; first exact: hWithin.
  exact: giusti_2_10_final_average hF.
split; last exact: giusti_2_10_outside_final_average_le hDiff.
move=> [k i] [j l] x hk hj.
exact: (giusti_2_10_final_disjoint hk hj).
Qed.
End Stopping.
