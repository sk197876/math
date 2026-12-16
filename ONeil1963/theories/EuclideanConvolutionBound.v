(** O'Neil (1963), Lemma 1.5. Combine the two estimates at
    the quantile of the first factor, keeping the values of
    the ordinary Euclidean convolution sections. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ProductMeasure PartialProductSections ParameterizedIntegral PartialFunctionUP.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage ConvolutionSectionSplit
  ConvolutionHighTruncation ConvolutionBoundedPart ConvolutionWeightedTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionBound.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure LM LM).
Variables (f g h low high : E -> R) (t a b c C w v d : R) (tail : \bar R).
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

Theorem oneil_1_5_euclidean_convolution_of_split_sections :
  0 < t -> 0 <= a -> 0 <= b -> 0 <= c -> 0 <= C -> 0 <= w ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> levels f -> levels g -> levels high -> levels h ->
  star f=a%:E -> star g=b%:E -> star high=c%:E ->
  integral (excess a f) w -> integral (excess b g) v -> integral (excess c high) d ->
  is_measure_measurable_function nu kernel -> measured (excess (w*b) high) ->
  (forall x, I x f (h x) /\ I x (fun y => clip y) (low x) /\ I x (excess a f) (high x)) ->
  (forall x, `|low x| <= C) -> ((t*a)%:E*avg g+tail=C%:E)%E -> measured (excess (C+c) h) ->
  (avg h <= t%:E*avg f*avg g+tail)%E.
Proof.
move=> t0 a0 b0 c0 C0 w0 f0 g0 levels_f levels_g levels_high levels_h f_star g_star high_star
  excess_f excess_g excess_high measured_kernel measured_high integrals low_bound C_value measured_h.
have count_all := euclidean_lebesgue_countably_measurable R m.
have positive_part x : 0 <= excess a f x by rewrite le_max lexx.
have excess_sections : measure_almost_everywhere Leb
    [set x | partial_function_graph
      (parameterized_integral Leb (partial_product_vertical_section
        (real_total_integrand (fun p : E*E => excess a f p.2*g (p.1-p.2))))) x (high x)%:E].
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
  apply: (parameterized_integral_specification _ _ _ _).2.
  by apply: (measure_integral_graph_equivalent _ (integrals x).2.2)=> y z.
have high_bound := @oneil_1_5_high_convolution_bound R m (excess a f) g high w v t b
  positive_part g0 w0 t0 b0 excess_f excess_g measured_kernel excess_sections levels_g levels_high measured_high g_star.
have splitting : measure_almost_everywhere Leb [set x | h x=low x+high x].
  apply: (@oneil_1_5_split_convolution_sections R E E Leb Leb f (fun x y => g (x-y)) h low high a LM LM f0).
  - apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
    exact: (integrals x).1.
  - apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
    exact: (integrals x).2.1.
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
  exact: (integrals x).2.2.
have split_bound : measure_almost_everywhere Leb [set x | `|h x| <= C + `|high x|].
  apply: (measure_almost_everywhere_mono LM _ splitting)=> x hx.
  change (h x=low x+high x) in hx.
  change (is_true (`|h x| <= C + `|high x|)).
  by rewrite hx; apply: le_trans (ler_normD _ _) _; exact: lerD (low_bound x) (lexx _).
have sum_bound := @oneil_1_5_maximal_bound_with_bounded_part_almost R E Leb high h t C c d LM count_all
  t0 C0 c0 levels_high levels_h high_star excess_high measured_h split_bound.
have avg_g0 := le_trans (@oneil_1_2_rearrangement_nonnegative R E Leb g t)
  (@oneil_1_2_rearrangement_below_average R E Leb g t t0).
have clipped_bound : (C%:E <= (t*a)%:E*avg g+tail)%E by rewrite C_value.
exact: (@oneil_1_5_add_clipped_and_excess R E E Leb Leb f g t a (avg h) C%:E (avg high) tail w
  LM count_all levels_f t0 a0 w0 f_star avg_g0 excess_f sum_bound clipped_bound high_bound).
Qed.

End EuclideanConvolutionBound.
