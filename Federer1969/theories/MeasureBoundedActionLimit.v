(** Federer (1969), 2.4.9, p. 85, reused in
    4.1.28, p. 385: bounded convergence identifies
    the limit of already known scalar action integrals.
    The original partial domains and all exceptional
    null sets are retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP ExtendedRealOrderTopology
  ExtendedRealOrderLimit PartialAbsolutePartsGraph PartialExtendedOrderLoci
  PartialDominatedConvergence MeasureUP MeasureAlmostUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureBoundedConvergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [measure_bounded_action_integral_limit]:
    the original dominated convergence theorem applied
    to scalar current actions in the support trimming
    argument of 4.1.28, p. 385. The value
    of the limiting integral is supplied by its
    defining law, not by a selected representative. *)
Theorem measure_bounded_action_integral_limit
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (f : nat -> partial_function X (extended_real_line R))
    (g h : partial_function X (extended_real_line R)) (a : nat -> R) (b : R) :
  is_measure_summable mu h ->
  (forall i, is_measure_integral mu (f i) (a i)%:E) ->
  is_measure_integral mu g b%:E ->
  (forall i, measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (f i)) h)) ->
  measure_almost_everywhere mu (partial_extended_convergence_locus f g) ->
  extended_order_limit (fun i => (a i)%:E) b%:E.
Proof.
move=> hH hA hB hDom hPointwise.
have [c [e [d [hC [hD [_ [_ hLimit]]]]]]] :=
  @measure_bounded_convergence R X mu hm f g h hH
    (fun i => (hA i).1) hB.1 hDom hPointwise.
have hValues : c=a.
  apply: funext=> i.
  exact: EFin_inj (measure_integral_unique (hC i) (hA i)).
have hValue : d=b := EFin_inj (measure_integral_unique hD hB).
by rewrite hValues hValue in hLimit.
Qed.
