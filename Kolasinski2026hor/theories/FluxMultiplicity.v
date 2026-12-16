(** MK2, Lemma 6.27(g), p. 27. Group the differentiated flux
    terms by the length of the gradient word. *)
From mathcomp Require Import all_boot all_order all_algebra reals perm.
From Federer Require Import ExteriorIndices Shuffles.
From MK2 Require Import CoordinateLeibniz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ShuffleMultiplicity.
Variables (R : realType) (m : nat) (s : seq 'I_m).
Variables a g : nat -> R.
Local Notation q := (size s).
Local Notation I := (selection_index q).
Local Notation left b := (@mk2_6_21_selected_word m s b).
Local Notation right b := (left (selection_flip q b)).

Local Lemma selected_word_partition (b : I) :
  (size (left b) + size (right b))%N = q.
Proof.
rewrite !mk2_6_21_selected_word_size.
by apply/eqP; rewrite -size_cat; exact: selection_partition_size.
Qed.

Local Lemma selected_word_complement_size (b : I) :
  size (right b) = (q - size (left b))%N.
Proof. by rewrite -[in RHS](selected_word_partition b) addnC addnK. Qed.

Local Lemma selected_word_proper (b : I) :
  (right b != [::]) = (size (left b) < q)%N.
Proof.
rewrite -[in RHS](selected_word_partition b) -[X in (X < _)%N]addn0 ltn_add2l.
by rewrite lt0n size_eq0.
Qed.

Local Definition selection_degree (b : I) : 'I_q.+1 :=
  Ordinal (@selected_size_index q b).

Local Lemma selection_degree_count (j : 'I_q.+1) :
  #|[pred b : I | selection_degree b == j]| = 'C(q,j).
Proof.
have hb : bijective (@selection_Lambda q j).
  exists (@Lambda_selection q j); [exact: selection_LambdaK | exact: Lambda_selectionK].
rewrite -card_Lambda -(bij_eq_card hb) /degree_selection card_sub.
apply: eq_card=> b; rewrite !inE.
change ((selection_degree b == j) = (size (selected_indices q b) == val j)).
by rewrite -val_eqE.
Qed.

(** The binomial coefficient in the flux estimate counts shuffles of
    positions. The argument still applies when coordinate letters repeat. *)
Theorem mk2_6_27_flux_shuffle_multiplicities :
  (\sum_(b : I | right b != [::]) a (size (right b)) * g (size (left b))) =
  \sum_(j < q) ('C(q,j))%:R * (a (q-j)%N * g j).
Proof.
have hDegree b : size (left b) = val (selection_degree b).
  by rewrite mk2_6_21_selected_word_size.
pose P (j : 'I_q.+1) := (j < q)%N.
rewrite (partition_big selection_degree P); last by move=> b; rewrite selected_word_proper hDegree.
pose F (j : nat) := ('C(q,j))%:R * (a (q-j)%N * g j).
have hW : (\sum_(j < q) F j) = \sum_(j < q.+1 | (j < q)%N) F j.
  exact: (big_ord_widen q.+1 F (leqnSn q)).
rewrite [in RHS]hW.
apply: eq_bigr=> j hj.
transitivity (\sum_(b : I | selection_degree b == j) (a (q-j)%N * g j)).
- apply: eq_big=> b.
    rewrite selected_word_proper hDegree.
    have hj' : (j < q)%N := hj.
    case hb : (selection_degree b == j).
    - have e : selection_degree b = j := eqP hb.
      by rewrite e hj'.
    - by rewrite ?andbF.
  move/andP=> [_ /eqP hb].
  by rewrite selected_word_complement_size hDegree hb.
- by rewrite sumr_const -[LHS]mulr_natl selection_degree_count.
Qed.
End ShuffleMultiplicity.
