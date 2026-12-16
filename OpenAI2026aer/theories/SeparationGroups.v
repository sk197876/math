(** OpenAI (2026), Proposition 4.3. Separation of
    the groups of entries of the initial configuration. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground.
From OpenAI2026aer Require Import NormalList ListMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationGroups.
Variables (R : realType) (k Q : nat).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation E := (R_n R k).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Variables (a : 'I_Q -> E) (g : 'I_Q -> bool) (t : R).

(** Source for [aer_separated_groups]: blueprint ct:new-matching
    and ct:separated. Keep one group and put all the remaining
    groups together. The labels of indices distinguish copies. *)
Definition aer_separated_groups :=
  (forall b, exists i, g i = b) /\
  forall i j, g i != g j -> 10*t <= N (a i-a j).

(** Source for [aer_group_region]: blueprint ct:separated,
    after eq:ct:bottom-sup. The regions are fixed at the root. *)
Definition aer_group_region (b : bool) : set X :=
  [set z | exists i, g i = b /\ N (z-a i) < 2*t].

(** Source for [aer_group_count]: blueprint ct:separated,
    before eq:ct:group-budget. Count indices, including all
    copies of a repeated entry. *)
Definition aer_group_count (b : bool) := #|[pred i | g i == b]|.

(** Source for [aer_group_region_open]: blueprint ct:separated,
    after eq:ct:bottom-sup. Use the same witnessing index at
    every point sufficiently near z. *)
Lemma aer_group_region_open b : open (aer_group_region b).
Proof.
rewrite openE=> z [i [gi near]].
apply/(metricType_numDomainType.nbhs_mdistP z _).
exists (2*t-N (z-a i)); first by rewrite /= subr_gt0.
move=> y close; exists i; split=> //.
have tri := inner_norm_triangle hB (y-z) (z-a i).
rewrite addrA subrK in tri.
have close' := ler_ltD (lexx (N (z-a i))) close.
rewrite addrCA subrr addr0 metric_sym inner_metric_distanceE addrC in close'.
exact (le_lt_trans tri close').
Qed.

Hypotheses (tp : 0 < t) (sep : aer_separated_groups).

(** Source for [aer_group_disjoint]: blueprint ct:separated,
    after eq:ct:bottom-sup. No point lies in two different
    regions. *)
Lemma aer_group_disjoint b c z :
  aer_group_region b z -> aer_group_region c z -> b = c.
Proof.
move=> [i [<- near]] [j [<- close]].
apply/eqP; rewrite -[g i == g j]negbK; apply/negP=> diff.
have le := sep.2 i j diff.
have tri := inner_norm_triangle hB (a i-z) (z-a j).
rewrite addrA subrK -[a i-z]opprB inner_normN in tri.
by move: le tri near close tp; lra.
Qed.

(** Source for [aer_group_near]: blueprint ct:separated,
    after eq:ct:bottom-sup. The group label of a nearby entry
    determines the group of the point. *)
Lemma aer_group_near b z i :
  N (z-a i) <= t -> (aer_group_region b z <-> g i = b).
Proof.
move=> near.
have inside : aer_group_region (g i) z by exists i; split=> //; move: near tp; lra.
split; first exact (aer_group_disjoint inside).
by move=> <-.
Qed.

(** Source for [aer_group_count_sum]: blueprint ct:separated,
    before eq:ct:group-budget. The two counts add to Q. *)
Lemma aer_group_count_sum b :
  (aer_group_count b + aer_group_count (~~ b))%N = Q.
Proof.
have eqn : [pred i | g i == ~~ b] =i [predC [pred i | g i == b]].
  by move=> i; rewrite !inE; case: b; case: (g i).
rewrite /aer_group_count (eq_card eqn) cardC.
by rewrite card_ord.
Qed.

(** Source for [aer_group_count_range]: blueprint ct:separated,
    before eq:ct:group-budget. The two reference multiplicities
    are positive and strictly smaller than Q. *)
Lemma aer_group_count_range b : (0 < aer_group_count b < Q)%N.
Proof.
have pos c : (0 < aer_group_count c)%N.
  have [i gi] := sep.1 c.
  by apply/card_gt0P; exists i; rewrite inE gi eqxx.
apply/andP; split; first exact (pos b).
by rewrite -[ltnRHS](@aer_group_count_sum b) -[ltnLHS]addn0 ltn_add2l pos.
Qed.

(** Source for [aer_group_matching_count]: blueprint ct:separated,
    before eq:ct:group-budget. Reindex the indicators by the
    permutation which matches the fibre to the initial list. *)
Theorem aer_group_matching_count (z : 'I_Q -> E) b :
  aer_matches z a t ->
  \sum_i (if z i \in aer_group_region b then (1 : R) else 0) =
    (aer_group_count b)%:R.
Proof.
move=> [p good].
have rhs : (aer_group_count b)%:R = \sum_(i < Q | g i == b) (1 : R).
  by rewrite sumr_const.
rewrite rhs [RHS]big_mkcond [RHS](reindex_inj (@perm_inj _ p)) /=.
apply: eq_bigr=> i _.
have eqn : (z i \in aer_group_region b) = (g (p i) == b).
  apply/idP/eqP.
  - move=> /set_mem h; exact ((@aer_group_near b (z i) (p i) (good i)).1 h).
  move=> eqn; exact (mem_set ((@aer_group_near b (z i) (p i) (good i)).2 eqn)).
by rewrite eqn.
Qed.
End SeparationGroups.
