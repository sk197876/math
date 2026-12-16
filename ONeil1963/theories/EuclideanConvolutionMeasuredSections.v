(** O'Neil (1963), Definition 1.3 and Lemma 1.5. The convolution
    defined by finite nonnegative section integrals is measurable.
    Its product integral may have infinite mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral MeasurableFunctionUP MeasurableGraphEquivalence
  CountablyMeasurableUP CountablyMeasurableFunctions CountablyMeasurableProduct LebesgueProductIntegrands
  ProductMeasure NonnegativeProductFubini PartialProductSections ParameterizedIntegral PartialFunctionUP
  PartialFunctionBasic SummableRealFunctionUP TotalScalarLpUP TotalScalarMeasurability
  ExtendedLatticeDensity RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionMeasuredSections.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure LM LM).
Local Notation NM := (product_measure_is_measure LM LM).
Variables (f g : E -> R).
Local Notation integrand := (real_total_integrand (fun p : E*E => f p.2*g (p.1-p.2))).
Local Notation section' x w :=
  (is_measure_integral Leb (real_total_integrand (fun y : E => f y*g (x-y))) w%:E).

Theorem oneil_1_3_measurable_finite_convolution :
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function nu integrand ->
  (forall x, exists w : R, section' x w) ->
  exists h : E -> R,
    is_measure_measurable_function Leb (partial_function_total (h : E -> real_line_metric R)) /\
    forall x, section' x (h x).
Proof.
move=> f0 g0 joint sections.
have [h values] := choice sections.
exists h; split; last exact: values.
have count_all := euclidean_lebesgue_countably_measurable R m.
have count_product := product_whole_countably_measurable LM LM count_all count_all.
have joint_count := @countably_measurable_function_on_countable_source R (E*E)%type (extended_real_line R)
  nu NM 0%E integrand (@extended_real_zero_closed R) count_product joint.
have joint0 := @real_total_nonnegative_almost R (E*E)%type nu NM _
  (fun p => mulr_ge0 (f0 p.2) (g0 (p.1-p.2))).
have mass := (@nonnegative_measurable_function_integral R (E*E)%type nu NM _ joint joint0).1.
have outer := @product_nonnegative_vertical_fubini R E E Leb Leb LM LM integrand _ mass joint_count joint0.
pose F := parameterized_integral Leb (partial_product_vertical_section integrand).
have graph x : partial_function_graph F x (h x)%:E.
  apply: (parameterized_integral_specification _ _ _ _).2.
  by apply: (measure_integral_graph_equivalent _ (values x))=> y z.
have embedded : is_measure_measurable_function Leb
    (partial_function_total (fun x : E => ((h x)%:E : extended_real_line R))).
  apply: (measurable_function_graph_equivalent _ outer.1)=> x z.
  split=> value.
  - exact: (partial_function_single_valued (graph x) value).
  change ((h x)%:E = z) in value.
  by rewrite -value; exact: graph.
have measured_h := @fine_density_measurable R E Leb LM (fun x => (h x)%:E) embedded.
exact: (total_scalar_real_measurable LM measured_h).
Qed.

End EuclideanConvolutionMeasuredSections.
