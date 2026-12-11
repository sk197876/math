(** Federer (1969), 4.1.28, pp. 385–386:
    the integer multiplicities in a finite absolute
    sum have finite nonzero support. Reuse the
    positive-superlevel finiteness proved for 2.1.1(12),
    p. 53, and the existing unit gap
    between distinct real integers. The original
    index set need not be countable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import NonnegativeSum NonnegativeSumCountable VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_integer_absolute_sum_finite_support]:
    supporting finite integer sum for the density
    in 4.1.28, pp. 385–386. A nonzero
    integer coefficient has absolute value at
    least one, so the preceding positive-threshold
    theorem applies to the actual full index set. *)
Theorem real_integer_absolute_sum_finite_support (R : realType)
    (I : choiceType) (C : set I) (a : I -> R) :
  (forall i, C i -> @real_integers R (a i)) ->
  (nonnegative_sum C (fun i => (`|a i|)%:E) < +oo)%E ->
  finite_set (C `&` [set i | a i != 0]).
Proof.
move=> hInteger hFinite.
have hThreshold := @nonnegative_sum_threshold_finite R I C
  (fun i => (`|a i|)%:E) 1%R (@ltr01 R) hFinite.
apply: (sub_finite_set _ hThreshold) => i [hCi hNonzero].
split; first exact: hCi.
change (is_true (a i != 0%R)) in hNonzero.
change (is_true ((1 : R)%:E <= (`|a i|)%:E)%E).
rewrite lee_fin leNgt; apply/negP => hSmall.
have hZero := real_integers_small (hInteger i hCi) hSmall.
by move: hNonzero; rewrite hZero eqxx.
Qed.
