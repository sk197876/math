(** O'Neil (1963), Definition 1.2, p. 130. The distribution
    measures strict superlevels of the absolute value. Its
    decreasing inverse gives the nonnegative rearrangement. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic ExtendedRealBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistributionRearrangement.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).

Definition oneil_1_2_distribution (t : R) : \bar R := mu [set x | t < `|f x|].

Definition oneil_1_2_rearrangement (s : R) : \bar R :=
  extended_real_sup ([set 0%E] `|` [set t%:E | t in [set t : R |
    0 <= t /\ (s%:E <= oneil_1_2_distribution t)%E]]).

Lemma oneil_1_2_distribution_antitone : is_measure mu ->
  forall a b, a <= b -> (oneil_1_2_distribution b <= oneil_1_2_distribution a)%E.
Proof.
move=> measure_mu a b ab; apply: (@measure_mono R X mu measure_mu)=> x bx.
exact: le_lt_trans ab bx.
Qed.

Lemma oneil_1_2_rearrangement_nonnegative s : (0 <= oneil_1_2_rearrangement s)%E.
Proof. by apply: extended_real_sup_upper; left. Qed.

Lemma oneil_1_2_rearrangement_antitone s t : s <= t ->
  (oneil_1_2_rearrangement t <= oneil_1_2_rearrangement s)%E.
Proof.
move=> st; apply: extended_real_sup_least=> a [->|[b [b0 covered] <-]].
- exact: oneil_1_2_rearrangement_nonnegative.
apply: extended_real_sup_upper; right; exists b; last by [].
split; first exact b0.
apply: le_trans _ covered; by rewrite lee_fin.
Qed.

Theorem oneil_1_2_rearrangement_strict_level (s a : R) : 0 <= a ->
  (a%:E < oneil_1_2_rearrangement s)%E <->
  exists b, a < b /\ (s%:E <= oneil_1_2_distribution b)%E.
Proof.
move=> a0; split.
- move=> high.
  case: (pselect (exists b, a < b /\ (s%:E <= oneil_1_2_distribution b)%E))=> // none.
  have upper : (oneil_1_2_rearrangement s <= a%:E)%E.
    apply: extended_real_sup_least=> z [->|[b [b0 covered] <-]].
    + by rewrite lee_fin.
    rewrite lee_fin leNgt; apply/negP=> above.
    by apply: none; exists b.
  by move: high; rewrite ltNge upper.
move=> [b [ab below]].
have member : (b%:E <= oneil_1_2_rearrangement s)%E.
  apply: extended_real_sup_upper; right; exists b; last by [].
  by split; first exact: le_trans a0 (ltW ab).
apply: lt_le_trans _ member; by rewrite lte_fin.
Qed.

Theorem oneil_1_2_rearrangement_inverse_bounds (s a : R) :
  is_measure mu -> 0 <= a ->
  ((s%:E <= oneil_1_2_distribution a)%E -> (a%:E <= oneil_1_2_rearrangement s)%E) /\
  ((oneil_1_2_distribution a < s%:E)%E -> (oneil_1_2_rearrangement s <= a%:E)%E).
Proof.
move=> measure_mu a0; split.
- move=> lower; apply: extended_real_sup_upper.
  right; exists a; last by [].
  by split.
move=> above; rewrite leNgt; apply/negP=> high.
have [b [ab covered]] := (oneil_1_2_rearrangement_strict_level s a0).1 high.
have order := oneil_1_2_distribution_antitone measure_mu (ltW ab).
have contradiction := le_trans covered order.
by rewrite ltNge contradiction in above.
Qed.

End DistributionRearrangement.
