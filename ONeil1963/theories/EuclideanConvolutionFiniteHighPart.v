(** O'Neil (1963), Lemma 1.5, equation (1.6). The estimate
    for the high convolution gives its finite quantile and
    a summable excess by Lemma 1.4. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP ProductMeasure PartialProductSections ParameterizedIntegral PartialFunctionUP.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageFiniteExcess
  ConvolutionHighTruncation EuclideanConvolutionBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionFiniteHighPart.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure LM LM).
Variables (f g h low high : E -> R) (t a b C w v K : R) (tail : \bar R).
Local Notation excess d k := (fun x => Num.max 0 (`|k x| - d)).
Local Notation clip x := (Num.min a (f x)).
Local Notation star f := (oneil_1_2_rearrangement Leb f t).
Local Notation avg f := (oneil_1_2_rearranged_average Leb f t).
Local Notation integral f w := (is_measure_integral Leb (real_total_integrand f) w%:E).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation measured f := (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation section' x z := (real_total_integrand (fun y : E => z y*g (x-y))).
Local Notation I x z w := (is_measure_integral Leb (section' x z) w%:E).
Local Notation kernel := (real_total_integrand (fun p : E*E => excess a f p.2*excess b g (p.1-p.2))).

Theorem oneil_1_5_euclidean_convolution_finite_high_part :
  0 < t -> 0 <= a -> 0 <= b -> 0 <= C -> 0 <= w -> (avg g <= K%:E)%E ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> levels f -> levels g -> levels high -> levels h ->
  star f=a%:E -> star g=b%:E -> integral (excess a f) w -> integral (excess b g) v ->
  is_measure_measurable_function nu kernel -> measured (excess (w*b) high) ->
  (forall x, I x f (h x) /\ I x (fun y => clip y) (low x) /\ I x (excess a f) (high x)) ->
  (forall x, `|low x| <= C) -> ((t*a)%:E*avg g+tail=C%:E)%E -> (forall c, measured (excess c h)) ->
  (avg h <= t%:E*avg f*avg g+tail)%E.
Proof.
move=> t0 a0 b0 C0 w0 finite_g positive_f positive_g levels_f levels_g levels_high levels_h
  star_f star_g excess_f excess_g measured_kernel measured_high sections low_cap exact_low measured_h.
have high0 x : 0 <= excess a f x by rewrite le_max lexx.
have actual : measure_almost_everywhere Leb
    [set x | partial_function_graph (parameterized_integral Leb
      (partial_product_vertical_section (real_total_integrand (fun p : E*E => excess a f p.2*g (p.1-p.2))))) x (high x)%:E].
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
  apply: (parameterized_integral_specification _ _ _ _).2.
  by apply: (measure_integral_graph_equivalent _ (sections x).2.2)=> y z.
have estimate := @oneil_1_5_high_convolution_bound R m (excess a f) g high w v t b
  high0 positive_g w0 t0 b0 excess_f excess_g measured_kernel actual levels_g levels_high measured_high star_g.
have fin_high : (avg high <= (w*K)%:E)%E.
  apply: le_trans estimate _.
  by rewrite (@EFinM R w K); apply: lee_wpmul2l; first rewrite lee_fin.
have [c [d [c0 [star_high [_ excess_high]]]]] :=
  @oneil_1_4_finite_quantile_and_excess R E Leb high t (w*K) LM
    (euclidean_lebesgue_countably_measurable R m) levels_high t0 fin_high.
exact: (@oneil_1_5_euclidean_convolution_of_split_sections R m f g h low high t a b c C w v d tail
  t0 a0 b0 c0 C0 w0 positive_f positive_g levels_f levels_g levels_high levels_h star_f star_g star_high
  excess_f excess_g excess_high measured_kernel measured_high sections low_cap exact_low (measured_h (C+c))).
Qed.

End EuclideanConvolutionFiniteHighPart.
