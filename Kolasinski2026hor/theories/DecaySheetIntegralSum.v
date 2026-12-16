(** Kolasiński, Lemmas 9.17 and 9.18. Integrate over the sum of
    the sheet varifolds. On the nonnegative parts the superlevel
    masses add, and Federer 2.4.8 integrates their countable sum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSum CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP LebesgueScalarMeasure
  TotalCountableNonnegativeIntegral NonnegativeSum NonnegativeSumSupport.
From MK2 Require Import ComparisonDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetIntegralSum.
Variables (R : realType) (X : choiceType) (J : countType) (mu : J -> set X -> \bar R).
Variable f : X -> R.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation whole := (fun A : set X => nonnegative_sum setT (fun j => mu j A)).
Local Notation levels nu := (fun t : R => if 0 < t then nu [set x | t < f x] else 0%E).

Theorem mk2_9_17_sheet_sum_nonnegative_integral (a : J -> \bar R) :
  (forall j, is_measure (mu j)) ->
  (forall j, measure_countably_measurable (mu j) setT) -> measure_countably_measurable whole setT ->
  (forall x, 0 <= f x) -> (forall j t, measure_measurable (mu j) [set x | t < f x]) ->
  (forall j, is_measure_integral (mu j) (real_total_integrand f) (a j)) ->
  is_measure_integral whole (real_total_integrand f) (nonnegative_sum setT a).
Proof.
move=> measures count_components count_whole nonnegative measured component_integrals.
have summed : is_measure_sum setT mu whole by move=> B.
have measure_whole := @measure_sum_is_measure R X J setT mu whole (fun j _ => measures j) summed.
have measured_whole t : measure_measurable whole [set x | t < f x].
  exact: (@measure_sum_measurable R X J setT mu whole [set x | t < f x]
    (fun j _ => measures j) summed (fun j _ => measured j t)).
have [b [whole_integral layer_whole]] := @mk2_9_4_integral_of_superlevel_masses R X whole measure_whole
  count_whole f nonnegative measured_whole.
have layer j : is_measure_integral Leb (partial_function_total (levels (mu j))) (a j).
  have [c [given layer_component]] := @mk2_9_4_integral_of_superlevel_masses R X (mu j) (measures j)
    (count_components j) f nonnegative (measured j).
  by rewrite (measure_integral_unique (component_integrals j) given).
have layer_nonnegative j t : (0 <= levels (mu j) t)%E.
  case: ifP=> _; last exact: lexx.
  exact: measure_nonnegative (measures j) _.
have layers := @total_countable_nonnegative_integral R R J Leb (lebesgue_scalar_is_measure R)
  setT (fun j => levels (mu j)) a (countableP _) (fun j _ => layer_nonnegative j) (fun j _ => layer j).
have layer_eq t : levels whole t = nonnegative_sum setT (fun j => levels (mu j) t).
  case: (boolP (0 < t))=> positive.
  - rewrite ?positive /whole; apply: nonnegative_sum_ext=> j _.
    by rewrite ?positive.
  rewrite ?(negbTE positive); symmetry.
  by apply: nonnegative_sum_zero=> j _; rewrite ?(negbTE positive).
have layer_value : is_measure_integral Leb (partial_function_total (levels whole)) (nonnegative_sum setT a).
  apply: (@measure_integral_graph_equivalent R R Leb _ _ _ _ layers)=> t z.
  change (nonnegative_sum setT (fun j => levels (mu j) t) = z <-> levels whole t = z).
  split; first exact: eq_trans (layer_eq t).
  exact: eq_trans (esym (layer_eq t)).
by rewrite -(measure_integral_unique layer_whole layer_value).
Qed.

End DecaySheetIntegralSum.
