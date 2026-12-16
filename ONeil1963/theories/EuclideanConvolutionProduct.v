(** O'Neil (1963), Lemma 1.4(2) and the upper truncation in
    Lemma 1.5, pp. 131--133. The integral of the convolution
    of the two nonnegative integrable pieces is the product
    of their integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation InnerMetric HilbertFormCompactness ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureBijectionIntegralTransport MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality MeasureNonnegativeIntegral
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP MeasureIntegralBounds CountablyMeasurableUP
  CountablyMeasurableProduct CountablyMeasurableSubsets CountablyMeasurableFunctions CountablyMeasurableNullModification MeasurableFunctionUP
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic ProductMeasure
  PartialProductSections ProductFunctionFubini ParameterizedIntegral ParameterizedIntegralUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionProduct.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure measure_Leb measure_Leb).
Local Notation measure_nu := (product_measure_is_measure measure_Leb measure_Leb).
Variables (f g : E -> R).
Local Notation kernel := (real_total_integrand (fun p : E*E => f p.2*g (p.1-p.2))).

Theorem oneil_1_4_convolution_product_integral (a b : R) :
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  is_measure_integral Leb (real_total_integrand f) a%:E ->
  is_measure_integral Leb (real_total_integrand g) b%:E ->
  is_measure_measurable_function nu kernel ->
  is_measure_integral Leb (parameterized_integral Leb (partial_product_vertical_section kernel)) (a*b)%:E.
Proof.
move=> f0 g0 integral_f integral_g measurable_kernel.
have nonnegative := @real_total_nonnegative_almost R (E*E)%type nu measure_nu
  _ (fun p => mulr_ge0 (f0 p.2) (g0 (p.1-p.2))).
have [integral _] := @nonnegative_measurable_function_integral R (E*E)%type nu measure_nu
  kernel measurable_kernel nonnegative.
have count_all := euclidean_lebesgue_countably_measurable R m.
have count_product := product_whole_countably_measurable measure_Leb measure_Leb count_all count_all.
have count_kernel : is_countably_measure_measurable_function nu (0 : extended_real_line R) kernel.
  constructor; first exact measurable_kernel.
  apply: (measurable_subset_countably_measurable measure_nu _ _ count_product).
  - exact: (measurable_function_nonzero_locus measure_nu (@extended_real_zero_closed R) measurable_kernel).
  exact: subsetT.
have [integral_vertical integral_horizontal] := @product_function_fubini R E E Leb Leb measure_Leb measure_Leb
  kernel (measure_lower_integral nu kernel) integral count_kernel.
have scaled := @real_total_integral_scale R E Leb measure_Leb f a b integral_f.
have horiz_value : is_measure_integral Leb (real_total_integrand (fun y => b*f y)) (a*b)%:E.
  by rewrite mulrC; exact scaled.
have same_value : is_measure_integral Leb
    (parameterized_integral Leb (partial_product_horizontal_section kernel)) (a*b)%:E.
  apply: (@measure_integral_almost_equal R E Leb measure_Leb _ _ _ horiz_value).
  apply: (@measure_almost_everywhere_mono R E Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> y _; exists (b*f y)%:E; split; first by rewrite real_total_integrand_graph.
  apply/parameterized_integral_specification.
  have translated := (measure_bijection_integral_iff measure_Leb
    (@euclidean_lebesgue_translation_bijection R m (-y)) _ _).2 integral_g.
  have section_integral : is_measure_integral Leb (real_total_integrand (fun x : E => g (x-y))) b%:E.
    apply: (measure_integral_graph_equivalent _ translated)=> x z.
    change (partial_function_graph (real_total_integrand g) (-y+x) z <->
      partial_function_graph (real_total_integrand (fun x : E => g (x-y))) x z).
    by rewrite real_total_integrand_graph !real_total_integrand_graph [-y+x]addrC.
  have factored := @real_total_integral_scale R E Leb measure_Leb (fun x => g (x-y)) b (f y) section_integral.
  rewrite [b*f y]mulrC.
  by apply: (measure_integral_graph_equivalent _ factored)=> x z.
by rewrite (measure_integral_unique integral_horizontal same_value) in integral_vertical.
Qed.

End EuclideanConvolutionProduct.
