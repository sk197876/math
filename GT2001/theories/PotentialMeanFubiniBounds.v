(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). Bounds on the signed segment sections pass to the
    outer integral. A finite majorant on the reverse sections
    bounds the integral of the nonnegative cutoff envelope. *)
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

Section MeanFubiniBounds.
Variables (R : realType) (X Y : choiceType).
Variables (alpha : set X -> \bar R) (beta : set Y -> \bar R).
Hypotheses (ha : is_measure alpha) (hb : is_measure beta).
Local Notation pair := (product_measure ha hb).
Local Notation count f := (is_countably_measure_measurable_function pair (0 : extended_real_line R) f).
Local Notation row f := (partial_product_vertical_section f).
Local Notation col f := (partial_product_horizontal_section f).
Local Notation Q := (@partial_extended_function_absolute_value R X).

Theorem gt_7_16_segment_section_bound
    (f g : partial_function (X*Y) (extended_real_line R)) (a b : \bar R) :
  is_measure_integral pair f a -> count f ->
  is_measure_integral pair g b -> count g ->
  measure_almost_everywhere alpha [set x : X | exists s t : R,
    is_measure_integral beta (row f x) s%:E /\
    is_measure_integral beta (row g x) t%:E /\ (`|s| <= t)%R] ->
  (`|a| <= b)%E.
Proof.
move=> hF hcF hG hcG hSections.
have hA := (@product_function_fubini R X Y alpha beta ha hb f a hF hcF).1.
have hB := (@product_function_fubini R X Y alpha beta ha hb g b hG hcG).1.
have [s [hs hS]] := @measure_integral_absolute_bound R X alpha ha _ _ hA.
apply: le_trans hS _.
apply: (@measure_integral_monotone R X alpha ha _ _ _ _ hs hB).
apply: (@measure_almost_everywhere_mono R X alpha ha _ _ _ hSections)=> x [c [d [hc [hd hBnd]]]].
have hc' := (parameterized_integral_specification beta (row f) x c%:E).2 hc.
have hd' := (parameterized_integral_specification beta (row g) x d%:E).2 hd.
exists (`|c|%R)%:E,d%:E; split.
- exists c%:E; split; first exact: hc'.
  exact: abse_EFin.
by split=> //; rewrite lee_fin.
Qed.

Theorem gt_7_16_reverse_section_bound
    (g : partial_function (X*Y) (extended_real_line R))
    (majorant : partial_function Y (extended_real_line R)) (a b : \bar R) :
  is_measure_integral pair g a -> count g ->
  is_measure_integral beta majorant b ->
  measure_almost_everywhere beta [set y : Y | exists c d : R,
    is_measure_integral alpha (col g y) c%:E /\
    partial_function_graph majorant y d%:E /\ (c <= d)%R] ->
  (a <= b)%E.
Proof.
move=> hG hcG hM hSections.
have hA := (@product_function_fubini R X Y alpha beta ha hb g a hG hcG).2.
apply: (@measure_integral_monotone R Y beta hb _ _ _ _ hA hM).
apply: (@measure_almost_everywhere_mono R Y beta hb _ _ _ hSections)=> y [c [d [hc [hd hCD]]]].
have hc' := (parameterized_integral_specification alpha (col g) y c%:E).2 hc.
by exists c%:E,d%:E; split=> //; split=> //; rewrite lee_fin.
Qed.
End MeanFubiniBounds.
