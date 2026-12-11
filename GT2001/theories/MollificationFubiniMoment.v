(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149, (7.15).
    The powered regularisation majorant has the same integral as
    the original power, by Fubini and the kernel mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ExtendedRealOrderTopology MeasureUP
  ProductMeasure CountablyMeasurableProduct CountablyMeasurableUP
  PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureNonnegativeIntegral MeasurableFunctionUP MeasurableGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic TotalNonnegativeProductIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MollificationFubiniMoment.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hm : is_measure mu) (hn : is_measure nu).
Local Notation pi := (product_measure hm hn).
Local Notation Int v f a := (is_measure_integral v (real_total_integrand f) a%:E).

Lemma gt_7_15_fubini_probability_kernel (K : X -> Y -> R) (f : Y -> R) (g : X -> R) a :
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  (forall x y, 0 <= K x y) -> (forall y, 0 <= f y) ->
  is_measure_measurable_function pi (real_total_integrand (fun z : X*Y => K z.1 z.2*f z.2)) ->
  (forall y, Int mu (fun x => K x y) 1) ->
  (forall x, Int nu (fun y => K x y*f y) (g x)) ->
  Int nu f a -> Int mu g a.
Proof.
move=> hMu hNu hK hf hP hMass hSection hInt.
pose F (z : X*Y) := ((K z.1 z.2*f z.2)%:E : extended_real_line R).
pose Q := partial_function_total F.
have hGraph z t : partial_function_graph (real_total_integrand (fun z : X*Y => K z.1 z.2*f z.2)) z t
  <-> partial_function_graph Q z t.
  by rewrite real_total_integrand_graph.
have hMeas := measurable_function_graph_equivalent hGraph hP.
have hQ0 z : (0 <= F z)%E by rewrite lee_fin /F mulr_ge0.
have hBoth := @product_whole_countably_measurable R X Y mu nu hm hn hMu hNu.
have hHorizontal y : is_measure_integral mu (partial_function_total (fun x => F (x,y))) (f y)%:E.
  have hi := @real_total_integral_scale R X mu hm (fun x => K x y) 1 (f y) (hMass y).
  rewrite mulr1 in hi.
  apply: (measure_integral_graph_equivalent _ hi)=> x t.
  by rewrite real_total_integrand_graph /F /= mulrC.
have hVertical x : is_measure_integral nu (partial_function_total (fun y => F (x,y))) (g x)%:E.
  apply: (measure_integral_graph_equivalent _ (hSection x))=> y t.
  by rewrite real_total_integrand_graph.
have hi := @total_nonnegative_product_sections R X Y mu nu hm hn F
  (fun y => (f y)%:E) hBoth hQ0 hMeas hHorizontal.
have hj := @total_nonnegative_product_vertical_sections R X Y mu nu hm hn F
  (fun x => (g x)%:E) hBoth hQ0 hMeas hVertical.
have hi' : is_measure_integral nu (partial_function_total (fun y : Y => (f y)%:E)) a%:E.
  apply: (measure_integral_graph_equivalent _ hInt)=> y t.
  by rewrite real_total_integrand_graph.
rewrite (measure_integral_unique hi hi') in hj.
apply: (measure_integral_graph_equivalent _ hj)=> x t.
by rewrite real_total_integrand_graph.
Qed.
End MollificationFubiniMoment.
