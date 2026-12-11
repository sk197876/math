(** Federer (1969), 4.2.6, p. 403: the functions theta_m.  For
    a = (a_1, ..., a_n) and m < n, theta_m(a) is characterised by
      card{i : a_i <= theta_m(a)} >= m + 1  and
      card{i : a_i >= theta_m(a)} >= n - m.
    Federer applies theta_m to the vectors (|x_1|, ..., |x_n|); here
    the function is defined on arbitrary real families and is applied
    to the absolute values later.  The value is the (m+1)-th smallest
    entry.  This file proves the two defining inequalities, the
    uniqueness of a number satisfying them (so that the definition by
    the printed condition is consistent), and the order properties
    used in 4.2.6: monotone substitution, the Lipschitz estimate for
    the maximum of the coordinate differences, monotonicity in m and
    the value on increasing families. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Supporting count of an initial segment of the natural numbers. *)
Lemma count_iota_lt k N :
  (k <= N)%N -> count (fun j => (j < k)%N) (iota 0 N) = k.
Proof.
move=> hk; rewrite -(subnKC hk) iotaD count_cat add0n.
rewrite (@eq_in_count _ _ predT (iota 0 k)); last first.
  by move=> j; rewrite mem_iota add0n=> /andP [_ h].
rewrite (@eq_in_count _ _ pred0 (iota k _)); last first.
  by move=> j; rewrite mem_iota=> /andP [h _] /=; rewrite ltnNge h.
by rewrite count_predT count_pred0 size_iota addn0.
Qed.

Section CubicalOrderStatistic.
Variable R : realType.
Variable n : nat.
Implicit Types (a b : 'I_n -> R) (t : R).

(** Source for [cubical_order_statistic]: theta_m of Federer 4.2.6,
    p. 403, applied to the family a; the (m+1)-th smallest entry. *)
Definition cubical_order_statistic a (m : nat) : R :=
  nth 0 (sort <=%R [seq a i | i <- enum 'I_n]) m.

Local Notation theta := cubical_order_statistic.

Let count_card (P : pred 'I_n) : count P (enum 'I_n) = #|[pred i | P i]|.
Proof. by rewrite cardE enumT /enum_mem size_filter. Qed.

Let sorted_seq a := sort <=%R [seq a i | i <- enum 'I_n].

Let sorted_seq_size a : size (sorted_seq a) = n.
Proof. by rewrite size_sort size_map size_enum_ord. Qed.

Let sorted_seq_sorted a : sorted <=%R (sorted_seq a).
Proof. exact: (sort_sorted (@le_total _ R)). Qed.

Let sorted_seq_count a (P : pred R) :
  count P (sorted_seq a) = #|[pred i | P (a i)]|.
Proof.
by rewrite -count_card /sorted_seq (permP (permEl (perm_sort _ _))) count_map.
Qed.

Let sorted_nth_le a i j : (i <= j < n)%N ->
  nth 0 (sorted_seq a) i <= nth 0 (sorted_seq a) j.
Proof.
move=> /andP [hij hj].
apply: (sorted_leq_nth le_trans lexx 0 (sorted_seq_sorted a)) => //;
  rewrite inE sorted_seq_size //.
exact: leq_ltn_trans hj.
Qed.

(** Source for [cubical_order_statistic_lower]: the first condition
    card{i : a_i <= theta_m(a)} >= m + 1 of Federer 4.2.6, p. 403. *)
Lemma cubical_order_statistic_lower a m :
  (m < n)%N -> (m.+1 <= #|[pred i | (a i <= theta a m)%R]|)%N.
Proof.
move=> hm; rewrite -(sorted_seq_count a (fun v => v <= theta a m)).
rewrite -(cat_take_drop m.+1 (sorted_seq a)) count_cat.
apply: leq_trans (leq_addr _ _).
have hsize : size (take m.+1 (sorted_seq a)) = m.+1.
  by rewrite size_takel // sorted_seq_size.
have /eqP -> : count (fun v => v <= theta a m) (take m.+1 (sorted_seq a))
    == size (take m.+1 (sorted_seq a)).
  rewrite -all_count; apply/(all_nthP 0)=> i hi.
  rewrite hsize in hi; rewrite nth_take //.
  by apply: sorted_nth_le; rewrite -ltnS hi.
by rewrite hsize.
Qed.

(** Source for [cubical_order_statistic_upper]: the second condition
    card{i : a_i >= theta_m(a)} >= n - m of Federer 4.2.6, p. 403. *)
Lemma cubical_order_statistic_upper a m :
  (m < n)%N -> (n - m <= #|[pred i | (theta a m <= a i)%R]|)%N.
Proof.
move=> hm; rewrite -(sorted_seq_count a (fun v => theta a m <= v)).
rewrite -(cat_take_drop m (sorted_seq a)) count_cat.
apply: leq_trans (leq_addl _ _).
have hsize : size (drop m (sorted_seq a)) = (n - m)%N.
  by rewrite size_drop sorted_seq_size.
have /eqP -> : count (fun v => theta a m <= v) (drop m (sorted_seq a))
    == size (drop m (sorted_seq a)).
  rewrite -all_count; apply/(all_nthP 0)=> i hi.
  rewrite hsize in hi; rewrite nth_drop.
  apply: sorted_nth_le; rewrite leq_addr /=.
  by rewrite -ltn_subRL.
by rewrite hsize.
Qed.

(** Supporting: the counting complement used in the uniqueness. *)
Let card_predC_sub (P : pred 'I_n) :
  #|[pred i | ~~ P i]| = (n - #|[pred i | P i]|)%N.
Proof.
have h := cardC [pred i | P i]; rewrite card_ord in h.
by rewrite -[X in (X - _)%N]h addKn; apply: eq_card.
Qed.

Let card_lt_complement a t :
  #|[pred i | (a i < t)%R]| = (n - #|[pred i | (t <= a i)%R]|)%N.
Proof.
rewrite -(card_predC_sub (fun i => t <= a i)).
by apply: eq_card=> i; rewrite !inE ltNge.
Qed.

(** Source for [cubical_order_statistic_le]: every t with
    card{i : a_i <= t} >= m + 1 satisfies theta_m(a) <= t; this gives
    the uniqueness implicit in "we define theta_m so that",
    Federer 4.2.6, p. 403. *)
Lemma cubical_order_statistic_le a m t :
  (m < n)%N -> (m.+1 <= #|[pred i | (a i <= t)%R]|)%N -> theta a m <= t.
Proof.
move=> hm hcard; rewrite leNgt; apply/negP=> hlt.
have hsub : (#|[pred i | (a i <= t)%R]| <= #|[pred i | (a i < theta a m)%R]|)%N.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
  exact: le_lt_trans hi hlt.
rewrite card_lt_complement in hsub.
have hup := cubical_order_statistic_upper a hm.
have : (m.+1 <= n - (n - m))%N.
  exact: leq_trans hcard (leq_trans hsub (leq_sub2l _ hup)).
by rewrite subKn ?ltnn // ltnW.
Qed.

(** Source for [cubical_order_statistic_ge]: every t with
    card{i : a_i >= t} >= n - m satisfies t <= theta_m(a);
    Federer 4.2.6, p. 403. *)
Lemma cubical_order_statistic_ge a m t :
  (m < n)%N -> (n - m <= #|[pred i | (t <= a i)%R]|)%N -> t <= theta a m.
Proof.
move=> hm hcard; rewrite leNgt; apply/negP=> hlt.
have hsub : (#|[pred i | (t <= a i)%R]| <= #|[pred i | (theta a m < a i)%R]|)%N.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
  exact: lt_le_trans hlt hi.
have hcompl : #|[pred i | theta a m < a i]| =
    (n - #|[pred i | (a i <= theta a m)%R]|)%N.
  rewrite -(card_predC_sub (fun i => a i <= theta a m)).
  by apply: eq_card=> i; rewrite !inE ltNge.
rewrite hcompl in hsub.
have hlow := cubical_order_statistic_lower a hm.
have : (n - m <= n - m.+1)%N.
  exact: leq_trans hcard (leq_trans hsub (leq_sub2l _ hlow)).
by rewrite -(subnSK hm) ltnn.
Qed.

(** Source for [cubical_order_statistic_unique]: the two printed
    conditions determine theta_m(a), Federer 4.2.6, p. 403. *)
Lemma cubical_order_statistic_unique a m t :
  (m < n)%N -> (m.+1 <= #|[pred i | (a i <= t)%R]|)%N ->
  (n - m <= #|[pred i | (t <= a i)%R]|)%N -> theta a m = t.
Proof.
move=> hm h1 h2; apply/eqP; rewrite eq_le.
by rewrite cubical_order_statistic_le // cubical_order_statistic_ge.
Qed.

(** Supporting: theta_m(a) is one of the entries of a. *)
Lemma cubical_order_statistic_entry a m :
  (m < n)%N -> exists i, theta a m = a i.
Proof.
move=> hm.
have hin : theta a m \in sorted_seq a.
  by apply: mem_nth; rewrite sorted_seq_size.
rewrite mem_sort in hin; case/mapP: hin=> i _ ->.
by exists i.
Qed.

(** Supporting: theta_m commutes with nondecreasing substitutions. *)
Lemma cubical_order_statistic_monotone a m (g : R -> R) :
  (m < n)%N -> {homo g : x y / x <= y} ->
  theta (fun i => g (a i)) m = g (theta a m).
Proof.
move=> hm hg; apply: cubical_order_statistic_unique=> //.
- apply: leq_trans (cubical_order_statistic_lower a hm) _.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE.
  exact: hg.
- apply: leq_trans (cubical_order_statistic_upper a hm) _.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE.
  exact: hg.
Qed.

(** Supporting: the estimate behind Lip(u_m) <= 1 in 4.2.6, p. 403. *)
Lemma cubical_order_statistic_lipschitz a b m (d : R) :
  (m < n)%N -> (forall i, `|a i - b i| <= d) ->
  `|theta a m - theta b m| <= d.
Proof.
move=> hm hab.
have h1 : theta a m <= theta b m + d.
  apply: cubical_order_statistic_le=> //.
  apply: leq_trans (cubical_order_statistic_lower b hm) _.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
  have := hab i; rewrite ler_norml=> /andP [h h']; lra.
have h2 : theta b m <= theta a m + d.
  apply: cubical_order_statistic_le=> //.
  apply: leq_trans (cubical_order_statistic_lower a hm) _.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
  have := hab i; rewrite ler_norml=> /andP [h h']; lra.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Supporting: theta_m <= theta_(m+1), used for u_m <= u_(m+1),
    Federer 4.2.6, p. 404. *)
Lemma cubical_order_statistic_succ a m :
  (m.+1 < n)%N -> theta a m <= theta a m.+1.
Proof.
move=> hm; apply: cubical_order_statistic_le; first exact: ltnW.
exact: ltnW (cubical_order_statistic_lower a hm).
Qed.

(** Supporting: bounds of theta_m inherited from the entries. *)
Lemma cubical_order_statistic_bounds a m (lo hi : R) :
  (m < n)%N -> (forall i, lo <= a i <= hi) ->
  lo <= theta a m <= hi.
Proof. by move=> hm hb; have [i ->] := cubical_order_statistic_entry a hm. Qed.

Let card_ord_lt k : (k <= n)%N -> #|[pred i : 'I_n | (i < k)%N]| = k.
Proof.
move=> hk; rewrite -count_card.
have -> : count (fun i : 'I_n => (i < k)%N) (enum 'I_n) =
    count (fun j => (j < k)%N) (map val (enum 'I_n)) by rewrite count_map.
by rewrite val_enum_ord count_iota_lt.
Qed.

(** Supporting: on an increasing family the statistic is the entry of
    index m; used for x in B, Federer 4.2.6, p. 404. *)
Lemma cubical_order_statistic_sorted a m (hm : (m < n)%N) :
  (forall i j : 'I_n, (i <= j)%N -> a i <= a j) ->
  theta a m = a (Ordinal hm).
Proof.
move=> ha; apply: cubical_order_statistic_unique=> //.
- apply: (leq_trans (eq_leq (esym (card_ord_lt hm)))).
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
  by rewrite ltnS in hi; exact: (ha i (Ordinal hm) hi).
- have hc := cardC [pred i : 'I_n | (i < m)%N].
  rewrite card_ord (card_ord_lt (ltnW hm)) in hc.
  have hnm : (n - m)%N = #|[predC [pred i : 'I_n | (i < m)%N]]|.
    by rewrite -[X in (X - _)%N]hc addKn.
  apply: (leq_trans (eq_leq hnm)).
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE -leqNgt=> hi.
  exact: (ha (Ordinal hm) i hi).
Qed.

End CubicalOrderStatistic.
