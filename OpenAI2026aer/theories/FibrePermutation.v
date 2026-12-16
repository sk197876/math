(** OpenAI (2026), Lemma 2.7. Independence of the choice
    of the enumeration of a fibre. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.
From OpenAI2026aer Require Import ScalarOrder OrderInterval.
From Federer Require Import MeasureFiniteUnionBound.
From OpenAI2026aer Require Import RankConcentration.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import NormalList ListMatching ListDirections OrderedFibres.
From OpenAI2026aer Require Import FibreMatching FibreSelection FibreEntries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibrePermutation.
Variables (R : realType) (q : nat).
Local Notation lineQ := ('I_q -> R)%type.

(** Source for [aer_order_comparison]: blueprint lt:config,
    second proof of finite selection. Test at a putative
    strict gap between two entries of the same rank. *)
Lemma aer_order_comparison (a b c d : lineQ) :
  aer_ordered_list a b -> aer_ordered_list c d ->
  (forall f : R -> R, (forall x, 0 <= f x) -> \sum_i f (a i) = \sum_i f (c i)) ->
  forall j, d j <= b j.
Proof.
move=> ab cd agree j; rewrite leNgt; apply/negP=> gap.
pose f (x : R) := if x <= b j then (1:R) else 0.
have unit x : 0 <= f x <= 1 by rewrite /f; case: ifP=> _; rewrite ?ler01 ?lexx.
have half : aer_halfline f (b j) (d j-b j).
  split=> // x; rewrite /f; first by move=> ->.
  rewrite addrC subrK=> high.
  by rewrite leNgt (lt_le_trans gap high).
have low := aer_order_gap (j := j) ab cd half (lexx _) (ltac:(by rewrite addrC subrK)).
by rewrite (agree f (fun x => (andP (unit x)).1)) leNgt ltrDr ltr01 in low.
Qed.

Variables (j : nat) (X : choiceType) (B : set X) (d : X -> \bar R).
Local Notation E := (R_n R j).
Variable g : X -> E.
Local Notation h a := (fun i => g (a i)).

(** Source for [aer_fibre_permutation]: blueprint lt:new-working-chart
    and lt:config. The list of heights with multiplicities is
    independent of the enumeration up to a permutation. *)
Theorem aer_fibre_permutation (a b : 'I_q -> X) :
  aer_fibre_entries B d a -> aer_fibre_entries B d b -> aer_matches (h a) (h b) 0.
Proof.
move=> ea eb.
have [r [p [L [K [_ _ _ lift]]]]] := aer_list_directions R j q.
rewrite -[0](mulr0 K); apply: (lift (h a) (h b) 0)=> i.
pose v x := p i (g x).
have sum (f : R -> R) (fn : forall x, 0 <= f x) :
    \sum_t f (v (a t)) = \sum_t f (v (b t)).
  have nn x := fn (v x).
  exact (EFin_inj (eq_trans (esym (aer_entry_sum ea nn)) (aer_entry_sum eb nn))).
have [c ac] := aer_order_exists (fun t => v (a t)).
have [e be] := aer_order_exists (fun t => v (b t)).
apply: (aer_order_match ac be)=> z.
have lo := aer_order_comparison ac be sum z.
have up := aer_order_comparison be ac (fun f fn => esym (sum f fn)) z.
have eq : c z = e z by apply/eqP; rewrite eq_le up lo.
by rewrite eq subrr normr0.
Qed.
End FibrePermutation.
