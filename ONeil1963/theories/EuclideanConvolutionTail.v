(** O'Neil (1963), Corollary 1.6, pp. 133–134.
    Apply the rearranged tail bound to the Euclidean convolution of
    Lemma 1.5 with its original section integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureIntegralUP
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP ProductMeasure
  LebesgueScalarMeasure TotalScalarCutoff.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  EuclideanConvolutionInequality RearrangedTailCorollary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionTail.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation nu := (product_measure LM LM).
Variables (f g h low high : E -> R) (t a b K w v : R).
Local Notation SF := (@oneil_1_2_rearrangement R E Leb f).
Local Notation SG := (@oneil_1_2_rearrangement R E Leb g).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f).
Local Notation above := [set x : R | t < x].
Local Notation excess b f := (fun x => Num.max 0 (`|f x| - b)).
Local Notation clip x := (Num.min a (f x)).
Local Notation integral f w := (is_measure_integral Leb (real_total_integrand f) w%:E).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation measured f := (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation I x z w := (is_measure_integral Leb
  (real_total_integrand (fun y : E => z y*g (x-y))) w%:E).
Local Notation kernel := (real_total_integrand (fun p : E*E => excess a f p.2*excess b g (p.1-p.2))).

Theorem oneil_1_6_euclidean_convolution_tail_bound (M : \bar R) :
  0 < t -> 0 <= a -> 0 <= b -> 0 <= w ->
  SF t=a%:E -> SG t=b%:E -> (avg f t < +oo)%E -> avg g t=K%:E ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  levels f -> levels g -> levels high -> levels h ->
  is_measure_measurable_function Leb (partial_function_total (g : E -> real_line_metric R)) ->
  (forall c, 0 < c -> (oneil_1_2_distribution Leb f c < +oo)%E) ->
  (forall s, 0 < s -> SG s \is a fin_num) ->
  is_measure_integral L (real_total_integrand (total_scalar_cutoff above
    (fun s => fine (avg f s)*fine (avg g s)))) M ->
  measured (fun x => clip x) ->
  integral (excess a f) w -> integral (excess b g) v ->
  is_measure_measurable_function nu kernel -> measured (excess (w*b) high) ->
  (forall x, I x f (h x) /\ I x (fun y => clip y) (low x) /\ I x (excess a f) (high x)) ->
  (forall c, measured (excess c h)) ->
  (avg h t <= M)%E.
Proof.
move=> t0 a0 b0 w0 quantile_f quantile_g finite_A value_g f0 g0 levels_f levels_g levels_high levels_h
  measured_g finite_f finite_g product measured_clip integral_f integral_g measured_kernel measured_high sections measured_h.
have finite_B : (avg g t < +oo)%E by rewrite value_g ltry.
apply: (@oneil_1_6_bound_by_product_of_decreasing_averages R E E Leb Leb f g t LM LM
  levels_f levels_g t0 finite_A finite_B (avg h t) M product).
move=> T T0 tail.
exact (@oneil_1_5_euclidean_convolution_inequality R m f g h low high t a b K w v T
  t0 a0 b0 w0 T0 quantile_f quantile_g value_g f0 g0 levels_f levels_g levels_high levels_h
  measured_g finite_f finite_g tail measured_clip integral_f integral_g measured_kernel measured_high sections measured_h).
Qed.

End EuclideanConvolutionTail.
