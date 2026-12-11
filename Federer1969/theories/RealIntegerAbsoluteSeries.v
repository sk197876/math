(** Federer (1969), 4.1.28, pp. 385–386:
    on each common tangent line, the summable
    integer coefficients of the successive area densities
    are eventually zero. This supporting arithmetic
    fact follows from the integer gap and the
    earlier nonnegative-series tail theorem of 2.1.1
    and 2.3.9, pp. 52–53 and 79–80.
    It is not a new hypothesis in the
    rectifiable-current characterization. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import NonnegativeSum NonnegativeSequenceTail VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_integer_absolute_series_eventually_zero]:
    the discrete coefficient step in the sum
    eta=sum_j eta_j used in Federer 4.1.28,
    pp. 385–386. Absolute summability is proved
    by the geometric density argument before this
    supporting lemma is applied. Indices here start
    at zero, shifting the printed indices by one. *)
Theorem real_integer_absolute_series_eventually_zero (R : realType)
    (a : nat -> R) :
  (forall i, @real_integers R (a i)) ->
  (nonnegative_sum setT (fun i => (`|a i|)%:E) < +oo)%E ->
  exists N, forall i, (N <= i)%N -> a i = 0.
Proof.
move=> hInteger hFinite.
have hPositive i : (0 <= (`|a i|)%:E)%E by rewrite lee_fin; exact: normr_ge0.
have [N hTail] := @nonnegative_sequence_tail_small R
  (fun i => (`|a i|)%:E) hPositive hFinite 1%R (@ltr01 R).
exists N => i hNi.
have hTerm : ((`|a i|)%:E <= nonnegative_sequence_tail
    (fun j => (`|a j|)%:E) N)%E.
  exact: (@nonnegative_sum_term R nat [set j | (N <= j)%N]
    (fun j => (`|a j|)%:E) i hNi).
have hSmall : (`|a i| < 1)%R.
  have h := le_lt_trans hTerm (hTail N (leqnn N)).
  by rewrite lte_fin in h.
exact: real_integers_small (hInteger i) hSmall.
Qed.
