(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163.
    Compare the signed segment integral on the averaging set with
    the envelope integral on the containing domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralAbsolute
  PartialFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph
  CountablyMeasurableUP ProductMeasure ProductFunctionFubini
  PartialProductSections ParameterizedIntegralUP ParameterizedIntegral ParameterizedIntegralLaws
  ExtendedRealOrderTopology.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSubsetProduct.
Variables (R : realType) (X Y : choiceType).
Variables (alpha : set X -> \bar R) (beta gamma : set Y -> \bar R).
Hypotheses (ha : is_measure alpha) (hb : is_measure beta) (hc : is_measure gamma).
Local Notation count mu f :=
  (is_countably_measure_measurable_function mu (0 : extended_real_line R) f).
Local Notation row f := (partial_product_vertical_section f).

Theorem gt_7_16_subset_segment_section_bound
    (f g : partial_function (X*Y) (extended_real_line R)) (a b : \bar R) :
  is_measure_integral (product_measure ha hb) f a -> count (product_measure ha hb) f ->
  is_measure_integral (product_measure ha hc) g b -> count (product_measure ha hc) g ->
  measure_almost_everywhere alpha [set x : X | exists s t : R,
    is_measure_integral beta (row f x) s%:E /\
    is_measure_integral gamma (row g x) t%:E /\ (`|s| <= t)%R] ->
  (`|a| <= b)%E.
Proof.
move=> hF hcF hG hcG hSections.
have hA := (@product_function_fubini R X Y alpha beta ha hb f a hF hcF).1.
have hB := (@product_function_fubini R X Y alpha gamma ha hc g b hG hcG).1.
have [s [hs hS]] := @measure_integral_absolute_bound R X alpha ha _ _ hA.
apply: le_trans hS _.
apply: (@measure_integral_monotone R X alpha ha _ _ _ _ hs hB).
apply: (@measure_almost_everywhere_mono R X alpha ha _ _ _ hSections)=> x [c [d [hc0 [hd hBnd]]]].
have hc' := (parameterized_integral_specification beta (row f) x c%:E).2 hc0.
have hd' := (parameterized_integral_specification gamma (row g) x d%:E).2 hd.
exists (`|c|%R)%:E,d%:E; split.
- exists c%:E; split; first exact: hc'.
  exact: abse_EFin.
by split=> //; rewrite lee_fin.
Qed.

End MeanSubsetProduct.
