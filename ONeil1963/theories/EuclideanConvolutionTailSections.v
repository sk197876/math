(** O'Neil (1963), Corollary 1.6. Choose the actual rearrangement
    quantiles and excess integrals, and recover the clipping data
    from the convolution sections. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normed_module pseudometric_normed_Zmodule num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology MeasureUP MeasureBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence MeasurableFunctionUP
  MeasurableGraphEquivalence MeasurableRealEmbedding PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff
  LebesgueScalarMeasure ProductMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageFiniteExcess RearrangedPositiveDensity
  RearrangedPrimitive EuclideanConvolutionTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionTailSections.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation nu := (product_measure LM LM).
Local Notation real_measured f :=
  (is_measure_measurable_function Leb (partial_function_total (f : E -> real_line_metric R))).
Local Notation measured f := (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation excess c f := (fun x => Num.max 0 (`|f x| - c)).
Local Notation clip c f := (fun x => Num.min c (f x)).
Local Notation int f := (real_total_integrand f).
Variables (f g h : E -> R).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f).
Local Notation section' x z w :=
  (is_measure_integral Leb (int (fun y : E => z y*g (x-y))) w%:E).

Lemma oneil_1_6_convolution_measurable_levels (z : E -> R) :
  real_measured z -> levels z.
Proof.
move=> measured_z c.
have absolute : continuous (fun u : real_line_metric R => (`|u| : real_line_metric R)).
  change (continuous (fun u : R^o => (`|u| : R^o))).
  exact: (@norm_continuous R R^o).
have opened := (continuousP _).1 absolute _ (@open_gt R c).
have preimage := measurable_function_open_preimage measured_z opened.
by rewrite partial_function_total_preimage in preimage.
Qed.

Lemma oneil_1_6_convolution_measurable_postcomposition (z : E -> R) (k : real_line_metric R -> real_line_metric R) :
  real_measured z -> continuous k -> measured (fun x => k (z x)).
Proof.
move=> measured_z cont.
have input := @real_total_scalar_measurable R E Leb LM z measured_z.
have output := @total_scalar_continuous_operation R E Leb LM z k cont input.
have embedding := measurable_total_real_embedding LM (total_scalar_real_measurable LM output).
apply: (measurable_function_graph_equivalent _ embedding)=> x u.
by rewrite real_total_integrand_graph.
Qed.

Theorem oneil_1_6_euclidean_convolution_from_sections (t w : R) :
  0 < t -> (avg f t < +oo)%E -> (avg g t < +oo)%E ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  real_measured f -> real_measured g -> real_measured h ->
  (forall c, 0 < c -> (oneil_1_2_distribution Leb f c < +oo)%E) ->
  (forall x, section' x f (h x)) ->
  (forall a, 0 <= a -> exists low high : E -> R, real_measured high /\
    forall x, section' x (clip a f) (low x) /\ section' x (excess a f) (high x)) ->
  (forall a b, 0 <= a -> 0 <= b ->
    is_measure_measurable_function nu (int (fun p : E*E => excess a f p.2*excess b g (p.1-p.2)))) ->
  is_measure_subset_integral L [set s : R | t < s] (int (fun s => fine (avg f s)*fine (avg g s))) w%:E ->
  (avg h t <= w%:E)%E.
Proof.
move=> t0 finite_f finite_g f0 g0 measured_f measured_g measured_h distribution_f full pieces product tail.
have levels_f := oneil_1_6_convolution_measurable_levels measured_f.
have levels_g := oneil_1_6_convolution_measurable_levels measured_g.
have levels_h := oneil_1_6_convolution_measurable_levels measured_h.
have [avg_f _] := @oneil_1_2_finite_average_and_density R E Leb f t LM levels_f t0 finite_f.
have [avg_g density_g] := @oneil_1_2_finite_average_and_density R E Leb g t LM levels_g t0 finite_g.
have g_fin s (pos : 0 < s) : (@oneil_1_2_rearrangement R E Leb g s) \is a fin_num.
  by move: (density_g s); rewrite /oneil_1_5_positive_rearranged_density pos.
have bound_f : (avg f t <= (fine (avg f t))%:E)%E by rewrite (fineK (avg_f t t0)).
have bound_g : (avg g t <= (fine (avg g t))%:E)%E by rewrite (fineK (avg_g t t0)).
have [a [u [a0 [quantile_f [u0 int_u]]]]] :=
  @oneil_1_4_finite_quantile_and_excess R E Leb f t (fine (avg f t)) LM
    (euclidean_lebesgue_countably_measurable R m) levels_f t0 bound_f.
have [b [v [b0 [quantile_g [_ int_v]]]]] :=
  @oneil_1_4_finite_quantile_and_excess R E Leb g t (fine (avg g t)) LM
    (euclidean_lebesgue_countably_measurable R m) levels_g t0 bound_g.
have [low [high [measured_high sections]]] := pieces a a0.
have measured_clip : measured (clip a f).
  apply: (@oneil_1_6_convolution_measurable_postcomposition f (fun u => Num.min a u) measured_f).
  by move=> y; apply: continuous_min; [exact: cvg_cst|exact: cvg_id].
have measured_excess (z : E -> R) c : real_measured z -> measured (excess c z).
  move=> measured_z.
  apply: (@oneil_1_6_convolution_measurable_postcomposition z (fun u => Num.max 0 (`|u| - c)) measured_z).
  change (continuous (fun u : R^o => (Num.max 0 (`|u| - c) : R^o))).
  move=> y; apply: (@continuous_max R R^o (fun _ => 0) (fun u => `|u| - c) y); first exact: cvg_cst.
  apply: cvgB; last exact: cvg_cst.
  exact: (@norm_continuous R R^o y).
have sections_full x : section' x f (h x) /\ section' x (clip a f) (low x) /\ section' x (excess a f) (high x).
  by split; [exact: full|exact: sections].
have tail_cut : is_measure_integral L (int (total_scalar_cutoff [set s : R | t < s]
    (fun s => fine (avg f s)*fine (avg g s)))) w%:E.
  apply: (measure_integral_graph_equivalent _ tail)=> s z.
  exact: (total_scalar_cutoff_integrand_graph [set s : R | t < s] _ s z).
exact: (@oneil_1_6_euclidean_convolution_tail_bound R m f g h low high t a b (fine (avg g t)) u v w%:E
  t0 a0 b0 u0 quantile_f quantile_g finite_f (esym (fineK (avg_g t t0))) f0 g0
  levels_f levels_g (oneil_1_6_convolution_measurable_levels measured_high) levels_h measured_g
  distribution_f g_fin tail_cut measured_clip int_u int_v (product a b a0 b0) (measured_excess high (u*b) measured_high)
  sections_full (fun c => measured_excess h c measured_h)).
Qed.

End EuclideanConvolutionTailSections.
