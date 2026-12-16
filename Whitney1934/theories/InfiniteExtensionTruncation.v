(** Whitney (1934), §12, pp. 71–73. Choose the truncation
    order from the distance to the closed set. These orders
    tend to infinity as the distance tends to zero, while
    each band's coefficient error obeys the required bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals sequences lra.
From Whitney1934 Require Import InfiniteExtensionScales.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionTruncation.
Variable R : realType.

Theorem whitney_12_infinite_extension_truncation (C : nat -> R) :
  (forall n, 0 <= C n) ->
  exists delta : nat -> R, exists order : R -> nat,
    (forall n, 0 < delta n) /\
    (forall t, 0 < t < delta 0%N ->
      delta (order t).+1 <= t < delta (order t)) /\
    (forall t, 0 < t < delta 0%N -> C (order t)*t < ((2:R)^+(order t))^-1) /\
    forall n t, 0 < t < delta n -> (n <= order t)%N.
Proof.
move=> C0.
have [delta [delta0 step small band]] := @whitney_12_infinite_extension_scales R C C0.
have decreasing n m : (n <= m)%N -> delta m <= delta n.
  have local i : delta i.+1 <= delta i.
    apply: ltW; apply: lt_trans (step i) _.
    by have := delta0 i; lra.
  exact: ((nonincreasing_seqP delta).1 local n m).
have degree_exists t : exists p, 0 < t < delta 0%N -> delta p.+1 <= t < delta p.
  case: (pselect (0 < t < delta 0%N))=> range; last by exists 0%N; move=> /range.
  have [p at_p] := band _ range.
  by exists p.
have [order select] := choice degree_exists.
exists delta, order; split; first exact: delta0.
split; first exact: select.
split.
- move=> t range.
  have [_ below] := andP (select t range).
  apply: le_lt_trans _ (small (order t)).
  exact (@ler_wpM2l R (C (order t)) (C0 _) t (delta (order t)) (ltW below)).
- move=> n t /andP [t0 below].
  have top : t < delta 0%N := lt_le_trans below (decreasing 0%N _ (leq0n n)).
  have [at_p _] := andP (select t (andb_true_intro (conj t0 top))).
  case: (leqP n (order t))=> // lt_order.
  have relation : ((order t).+1 <= n)%N := lt_order.
  by move: (lt_le_trans below (le_trans (decreasing _ _ relation) at_p)); rewrite ltxx.
Qed.

End InfiniteExtensionTruncation.
