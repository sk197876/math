(** O'Neil (1963), Lemma 1.5, equation (1.6), pp. 132--133.
    Apply Lemma 1.4(2) to the L¹ high part of the first input.
    The convolution with the high part of the second input
    supplies the integrable majorant for the output excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  HilbertFormCompactness ExtendedRealOrderTopology MeasureUP MeasureBasic CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralAbsolute MeasureIntegralComparison MeasureSummableFiniteValues
  MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureAbsoluteSummability PartialFunctionUP
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  ProductMeasure ProductSections PartialProductSections ParameterizedIntegral ParameterizedIntegralUP.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping
  EuclideanConvolutionProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionHighTruncation.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure measure_Leb measure_Leb).
Variables (f g h : E -> R) (a b t u : R).
Local Notation excess c f := (fun x => Num.max 0 (`|f x| - c)).
Local Notation kernel g := (real_total_integrand (fun p : E*E => f p.2*g (p.1-p.2))).
Local Notation convolve g := (parameterized_integral Leb (partial_product_vertical_section (kernel g))).

Theorem oneil_1_5_high_convolution_bound :
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> 0 <= a -> 0 < t -> 0 <= u ->
  is_measure_integral Leb (real_total_integrand f) a%:E ->
  is_measure_integral Leb (real_total_integrand (excess u g)) b%:E ->
  is_measure_measurable_function nu (kernel (excess u g)) ->
  measure_almost_everywhere Leb [set x | partial_function_graph (convolve g) x (h x)%:E] ->
  (forall r, measure_measurable Leb [set x | r < `|g x|]) ->
  (forall r, measure_measurable Leb [set x | r < `|h x|]) ->
  is_measure_measurable_function Leb (real_total_integrand (excess (a*u) h)) ->
  oneil_1_2_rearrangement Leb g t = u%:E ->
  (oneil_1_2_rearranged_average Leb h t <= a%:E*oneil_1_2_rearranged_average Leb g t)%E.
Proof.
move=> f0 g0 a0 t0 u0 integral_f integral_g measurable_kernel h_value g_levels h_levels measured_excess quantile.
have exc0 x : 0 <= excess u g x by rewrite le_max lexx.
have integral_c := @oneil_1_4_convolution_product_integral R m f (excess u g) a b
  f0 exc0 integral_f integral_g measurable_kernel.
have c_finite := @measure_summable_finite_almost R E Leb measure_Leb (convolve (excess u g))
  (ex_intro _ (a*b) integral_c).
have count_all := euclidean_lebesgue_countably_measurable R m.
have order : measure_almost_everywhere Leb
    (partial_extended_le_locus (partial_extended_function_absolute_value
      (real_total_integrand (excess (a*u) h))) (convolve (excess u g))).
  apply: (@measure_almost_everywhere_mono R E Leb measure_Leb _ _ _
    (measure_almost_everywhere_and measure_Leb h_value c_finite)).
  move=> x [hx [v [c_value v_finite]]].
  rewrite -(fineK v_finite) in c_value.
  pose c := fine v.
  have ih : is_measure_integral Leb (real_total_integrand (fun y : E => f y*g (x-y))) (h x)%:E.
    apply: (measure_integral_graph_equivalent _ ((parameterized_integral_specification _ _ _ _).1 hx)).
    by move=> y z.
  have ic : is_measure_integral Leb (real_total_integrand (fun y : E => f y*excess u g (x-y))) c%:E.
    apply: (measure_integral_graph_equivalent _ ((parameterized_integral_specification _ _ _ _).1 c_value)).
    by move=> y z.
  have h0 : 0 <= h x.
    have nonnegative := @real_total_nonnegative_almost R E Leb measure_Leb _ (fun y => mulr_ge0 (f0 y) (g0 (x-y))).
    have lower := measure_lower_integral_nonnegative measure_Leb nonnegative.
    by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) ih.2.2) lee_fin in lower.
  have c0 : 0 <= c.
    have nonnegative := @real_total_nonnegative_almost R E Leb measure_Leb _ (fun y => mulr_ge0 (f0 y) (exc0 (x-y))).
    have lower := measure_lower_integral_nonnegative measure_Leb nonnegative.
    by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) ic.2.2) lee_fin in lower.
  have majorant := @real_total_integral_add R E Leb measure_Leb _ _ _ _
    (@real_total_integral_scale R E Leb measure_Leb f a u integral_f) ic.
  have point y : f y*g (x-y) <= u*f y+f y*excess u g (x-y).
    rewrite [u*f y]mulrC -mulrDr.
    apply: (@ler_wpM2l R (f y) (f0 y)).
    by rewrite -lerBlDl (ger0_norm (g0 (x-y))) le_max lexx orbT.
  have cap := @measure_integral_monotone R E Leb measure_Leb _ _ _ _ ih majorant
    (@real_total_pointwise_order_almost R E Leb measure_Leb _ _ point).
  rewrite lee_fin [u*a]mulrC in cap.
  have above : 0 <= excess (a*u) h x by rewrite le_max lexx.
  exists (excess (a*u) h x)%:E,c%:E; split.
  - exists (excess (a*u) h x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin (ger0_norm above).
  split; first exact c_value.
  by rewrite lee_fin (ger0_norm h0) ge_max c0 /= lerBlDr addrC.
have [[w iw] _] := measure_dominated_summable measure_Leb measured_excess (ex_intro _ (a*b) integral_c) order.
have [p [ip abs_bound]] := measure_integral_absolute_bound measure_Leb iw.
have cost := le_trans abs_bound (measure_integral_monotone measure_Leb ip integral_c order).
rewrite abse_EFin lee_fin in cost.
have upper := @oneil_1_4_rearranged_average_excess_upper R E Leb h t (a*u) w%:E
  measure_Leb count_all h_levels t0 (mulr_ge0 a0 u0) iw.
have exact_g := @oneil_1_4_rearranged_average_clipping R E Leb g t u b%:E
  measure_Leb count_all g_levels t0 u0 quantile integral_g.
have scaled : (t%:E*oneil_1_2_rearranged_average Leb h t <= t%:E*(a%:E*oneil_1_2_rearranged_average Leb g t))%E.
  apply: le_trans upper _.
  rewrite (muleCA t%:E) exact_g -!EFinD -EFinM lee_fin.
  have e : a*(t*u+b) = t*(a*u)+a*b by ring.
  rewrite e lerD2l.
  exact: le_trans (ler_norm w) cost.
have finite_t : t%:E \is a fin_num by [].
have positive_t : (0 < t%:E)%E by rewrite lte_fin.
by rewrite (lee_pmul2l finite_t positive_t) in scaled.
Qed.

End ConvolutionHighTruncation.
