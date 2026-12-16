(** Menne (2010), proof of Theorem 2.5(2), p. 375.
    The sheets active at a point have cardinality Q. Enumerating
    these sheets recovers the Q-point at every point where all
    the enumerated sheets are defined. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureBasic CountingMeasure CountingFinitePredicate
  NonnegativeSumProduct.
From Menne2010 Require Import MultiplePoints MultiplicityUpperSemicontinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.

Section ActiveSheetCount.
Variables (R : realType) (V : metricType R) (I : choiceType).

Lemma menne_sheet_tuple_count k (e : 'I_k -> I) (y : I -> V) (w : V) :
  injective e ->
  @counting_measure R I [set i | (e @` setT) i /\ y i = w] =
  (menne_atom_count [tuple y (e j) | j < k] w)%:R%:E.
Proof.
move=> e_inj.
have fibres_equal :
    [set i | (e @` setT) i /\ y i = w] =
    e @` [set j | y (e j) == w].
  apply/seteqP; split=> i.
  - by move=> [[j _ <-] value]; exists j=> //; apply/eqP.
  - by move=> [j /eqP value <-]; split=> //; exists j.
rewrite fibres_equal counting_measure_sum.
rewrite nonnegative_sum_injective_image; last first.
- by move=> j _; rewrite lee_fin ler01.
- by move=> j l _ _; exact: e_inj.
rewrite -counting_measure_sum counting_finite_predicate menne_atom_count_card.
congr (_%:R%:E).
apply: eq_card=> j; by rewrite inE tnth_mktuple.
Qed.

Variable Q : nat.
Variables (D : set I) (y : I -> V) (P : menne_qpoint V Q).
Hypothesis counts : forall w,
  @counting_measure R I [set i | D i /\ y i = w] =
  (menne_multiplicity P w)%:R%:E.

Theorem menne_active_sheet_count :
  exists e : 'I_Q -> I, injective e /\
    D = e @` setT /\ P = menne_qpoint_of_tuple [tuple y (e j) | j < Q].
Proof.
pose fibre w := [set i | D i /\ y i = w].
have finite_fibre w : finite_set (fibre w).
  apply: contrapT=> infinite.
  have h := counts w.
  by rewrite (@counting_measure_infinite R I _ infinite) in h.
have support_image : y @` D `<=` menne_qpoint_support P.
  move=> w [i hi <-].
  have nz : ((1 : R)%:E <= @counting_measure R I (fibre (y i)))%E.
    have sub : [set i] `<=` fibre (y i) by move=> _ ->; split.
    have lower := measure_mono (counting_measure_is_measure R I) sub.
    have e : [set i] = [set` [fset i]%fset] by apply/seteqP; split=> z; rewrite /= inE; move/eqP.
    by rewrite e counting_measure_finite cardfs1 in lower.
  move: nz; rewrite (counts (y i)) lee_fin ler1n.
  by [].
have sup_finite : finite_set (menne_qpoint_support P).
  rewrite -(menne_qpoint_atomsK P).
  have e : menne_qpoint_support (menne_qpoint_of_tuple (menne_qpoint_atoms P)) =
      (tnth (menne_qpoint_atoms P)) @` setT.
    apply/seteqP; split=> w.
    - move/menne_qpoint_supportE=> /tnthP [j hj]; by exists j.
    - move=> [j _ <-]; apply/menne_qpoint_supportE; exact: mem_tnth.
  rewrite e; apply: finite_image; exact: finite_finset.
have finite_D : finite_set D.
  have e : D = \bigcup_(w in menne_qpoint_support P) fibre w.
    apply/seteqP; split=> i.
    - move=> hi; exists (y i); last by split.
      by apply: support_image; exists i.
    - by move=> [w _ [hi _]].
  rewrite e; exact: bigcup_finite sup_finite (fun w _ => finite_fibre w).
have [k hk] := (finite_setP _).1 finite_D.
have hcard : [set: 'I_k] #= D := card_eq_trans (card_esym card_II) (card_esym hk).
have /card_bijP [b bij_b] := hcard.
have [b_inv b_left b_right] := bij_b.
pose j_in (j : 'I_k) : [set: 'I_k] :=
  @SigSub _ _ [set: 'I_k] j (@mem_set _ setT j Logic.I).
pose e j := val (b (j_in j)).
have e_inj : injective e.
  move=> j l eq.
  have eq_b : b (j_in j) = b (j_in l) := val_inj eq.
  have eq_j := can_inj b_left eq_b.
  by move: (congr1 val eq_j).
have e_D : D = e @` setT.
  apply/seteqP; split=> i.
  - move=> hi.
    pose j := b_inv (@SigSub _ _ D i (mem_set hi)).
    exists (val j)=> //.
    rewrite /e.
    have -> : j_in (val j) = j by apply: val_inj.
    by rewrite /j b_right.
  - move=> [j _ <-]; exact: (set_mem (valP (b (j_in j)))).
pose t := [tuple y (e j) | j < k].
have count_t w : menne_atom_count t w = menne_multiplicity P w.
  have h := counts w.
  rewrite e_D (menne_sheet_tuple_count y w e_inj) in h.
  by case: h=> /eqP; rewrite eqr_nat=> /eqP.
have perm : perm_eq (val t) (val (menne_qpoint_atoms P)).
  apply/allP=> w _; apply/eqP.
  change (menne_atom_count t w = menne_multiplicity
    (menne_qpoint_of_tuple (menne_qpoint_atoms P)) w).
  by rewrite menne_qpoint_atomsK count_t.
have eq_k : k = Q by move: (perm_size perm); rewrite !size_tuple.
subst Q.
exists e; split=> //; split=> //.
apply: menne_qpoint_ext=> w.
change (menne_multiplicity P w = menne_atom_count t w).
by rewrite count_t.
Qed.

End ActiveSheetCount.
