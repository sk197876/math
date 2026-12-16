(** O'Neil (1963), Lemma 1.5. Combine the two pieces of the
    convolution when the clipped part has a constant bound.
    The excess of the sum is dominated by the corresponding
    excess of its high part. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP CountablyMeasurableUP MeasurableFunctionUP MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureIntegralAbsolute MeasureIntegralComparison MeasureAbsoluteSummability SummableRealFunctionUP.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionBoundedPart.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (f h : X -> R) (t C b w : R).
Local Notation Sf := (oneil_1_2_rearrangement mu f t).
Local Notation A f := (oneil_1_2_rearranged_average mu f t).
Local Notation levels g := (forall z, measure_measurable mu [set x | z < `|g x|]).
Local Notation excess c g := (fun x => Num.max 0 (`|g x| - c)).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem oneil_1_5_maximal_bound_with_bounded_part_almost :
  is_measure mu -> measure_countably_measurable mu setT ->
  0 < t -> 0 <= C -> 0 <= b -> levels f -> levels h -> Sf=b%:E ->
  I (excess b f) w -> is_measure_measurable_function mu (real_total_integrand (excess (C+b) h)) ->
  measure_almost_everywhere mu [set x | `|h x| <= C + `|f x|] -> (A h <= C%:E+A f)%E.
Proof.
move=> measure_mu count_mu t0 C0 b0 measured_f measured_h at_b integral_f measured_excess split_bound.
have nonnegative (c : R) (g : X -> R) (x : X) : 0 <= excess c g x.
  change (is_true (0 <= Num.max 0 (`|g x| - c))).
  by rewrite le_max lexx.
have point x : `|h x| <= C + `|f x| -> `|excess (C+b) h x| <= excess b f x.
  move=> bound_x.
  rewrite (ger0_norm (nonnegative _ _ _)).
  change (is_true (Num.max 0 (`|h x| - (C+b)) <= Num.max 0 (`|f x| - b))).
  rewrite ge_max (nonnegative b f x) andTb.
  have compare : `|h x| - (C+b) <= `|f x| - b.
    have same : (`|f x| - b)+(C+b)=C + `|f x| by ring.
    by rewrite lerBlDr same.
  by apply: le_trans compare _; rewrite le_max lexx orbT.
have majorant : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (excess (C+b) h)))
    (real_total_integrand (excess b f))).
  apply: (measure_almost_everywhere_mono measure_mu _ split_bound)=> x bound_x.
  exists (`|excess (C+b) h x|)%:E,(excess b f x)%:E; split.
  - exists (excess (C+b) h x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin; exact: point x bound_x.
have [[v integral_h] _] := measure_dominated_summable measure_mu measured_excess (ex_intro _ w integral_f) majorant.
have [p [int_abs v_bound]] := measure_integral_absolute_bound measure_mu integral_h.
have mass := le_trans v_bound (measure_integral_monotone measure_mu int_abs integral_f majorant).
rewrite abse_EFin lee_fin in mass.
have up := @oneil_1_4_rearranged_average_excess_upper R X mu h t (C+b) v%:E measure_mu count_mu
  measured_h t0 (addr_ge0 C0 b0) integral_h.
have f_eq := @oneil_1_4_rearranged_average_clipping R X mu f t b w%:E measure_mu count_mu measured_f t0 b0 at_b integral_f.
have t_fin : t%:E \is a fin_num by [].
have t_E0 : (0 < t%:E)%E by rewrite lte_fin.
have C_E0 : (0 <= C%:E)%E by rewrite lee_fin.
have Af0 : (0 <= A f)%E := le_trans (oneil_1_2_rearrangement_nonnegative mu f t)
  (@oneil_1_2_rearrangement_below_average R X mu f t t0).
have rhs : (t%:E * (C%:E+A f) = (t*(C+b))%:E+w%:E)%E.
  rewrite (ge0_muleDr _ C_E0 Af0) f_eq -EFinM addeA.
  by rewrite -[(t*C)%:E+(t*b)%:E]EFinD -mulrDr.
rewrite -(lee_pmul2l t_fin t_E0) rhs.
apply: le_trans up _.
by apply: leeD (lexx _) _; rewrite lee_fin; exact: le_trans (ler_norm _) mass.
Qed.

Theorem oneil_1_5_maximal_bound_with_bounded_part :
  is_measure mu -> measure_countably_measurable mu setT ->
  0 < t -> 0 <= C -> 0 <= b -> levels f -> levels h -> Sf=b%:E ->
  I (excess b f) w -> is_measure_measurable_function mu (real_total_integrand (excess (C+b) h)) ->
  (forall x, `|h x| <= C + `|f x|) -> (A h <= C%:E+A f)%E.
Proof.
move=> measure_mu count_mu t0 C0 b0 measured_f measured_h at_b integral_f measured_excess split_bound.
apply: (oneil_1_5_maximal_bound_with_bounded_part_almost measure_mu count_mu t0 C0 b0
  measured_f measured_h at_b integral_f measured_excess).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
exact: split_bound x.
Qed.

End ConvolutionBoundedPart.
