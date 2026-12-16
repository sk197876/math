(** O'Neil (1963), Lemma 1.5. Combine the Euclidean high
    and clipped sections and the actual weighted tail. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP ProductMeasure MeasureDensity
  LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  EuclideanConvolutionFiniteHighPart EuclideanConvolutionClippedSections.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionInequality.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation nu := (product_measure LM LM).
Variables (f g h low high : E -> R) (t a b K w v T : R).
Local Notation SF := (@oneil_1_2_rearrangement R E Leb f).
Local Notation SG := (@oneil_1_2_rearrangement R E Leb g).
Local Notation density := (partial_function_total (fun x : R =>
  (oneil_1_5_positive_rearranged_density Leb g x : extended_real_line R))).
Local Notation weight := (measure_with_density L density).
Local Notation above := [set x : R | t < x].
Local Notation excess b f := (fun x => Num.max 0 (`|f x| - b)).
Local Notation clip x := (Num.min a (f x)).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f t).
Local Notation integral f w := (is_measure_integral Leb (real_total_integrand f) w%:E).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation measured f := (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation section' x z := (real_total_integrand (fun y : E => z y*g (x-y))).
Local Notation I x z w := (is_measure_integral Leb (section' x z) w%:E).
Local Notation kernel := (real_total_integrand (fun p : E*E => excess a f p.2*excess b g (p.1-p.2))).

Theorem oneil_1_5_euclidean_convolution_inequality :
  0 < t -> 0 <= a -> 0 <= b -> 0 <= w -> 0 <= T ->
  SF t=a%:E -> SG t=b%:E -> avg g=K%:E ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  levels f -> levels g -> levels high -> levels h ->
  is_measure_measurable_function Leb (partial_function_total (g : E -> real_line_metric R)) ->
  (forall c, 0 < c -> (oneil_1_2_distribution Leb f c < +oo)%E) ->
  (forall s, 0 < s -> SG s \is a fin_num) ->
  is_measure_subset_integral weight above (partial_function_total (fun x : R => (SF x : extended_real_line R))) T%:E ->
  measured (fun x => clip x) ->
  integral (excess a f) w -> integral (excess b g) v ->
  is_measure_measurable_function nu kernel -> measured (excess (w*b) high) ->
  (forall x, I x f (h x) /\ I x (fun y => clip y) (low x) /\ I x (excess a f) (high x)) ->
  (forall c, measured (excess c h)) ->
  (avg h <= t%:E*avg f*avg g+T%:E)%E.
Proof.
move=> t0 a0 b0 w0 T0 quantile_f quantile_g value_g f0 g0 levels_f levels_g levels_high levels_h
  measured_g finite_f finite_g tail measured_clip integral_f integral_g measured_kernel measured_high sections measured_h.
pose C := (t*a)*K+T.
have K0 : 0 <= K.
  have estimate := le_trans (@oneil_1_2_rearrangement_nonnegative R E Leb g t)
    (@oneil_1_2_rearrangement_below_average R E Leb g t t0).
  by rewrite value_g lee_fin in estimate.
have C0 : 0 <= C := addr_ge0 (mulr_ge0 (mulr_ge0 (ltW t0) a0) K0) T0.
have exact_C : ((t*a)%:E*avg g+T%:E = C%:E)%E by rewrite value_g -EFinM -EFinD.
have clipped := @oneil_1_5_euclidean_clipped_section_bound R m f g low t a K T
  t0 a0 T0 quantile_f value_g f0 g0 levels_f measured_g finite_f finite_g tail measured_clip
  (fun x => (sections x).2.1).
apply: (@oneil_1_5_euclidean_convolution_finite_high_part R m f g h low high t a b C w v K T%:E
  t0 a0 b0 C0 w0 _ f0 g0 levels_f levels_g levels_high levels_h quantile_f quantile_g
  integral_f integral_g measured_kernel measured_high sections clipped exact_C measured_h).
by rewrite value_g.
Qed.

End EuclideanConvolutionInequality.
