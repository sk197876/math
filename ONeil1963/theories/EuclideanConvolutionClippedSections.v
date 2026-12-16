(** O'Neil (1963), Lemma 1.5, equation (1.7).
    The Euclidean translates of the second factor have the
    same distribution and give the uniform clipped bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP MeasureSubsetIntegral
  MeasureAlmostUP MeasureAlmostBasic CountablyMeasurableUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialFunctionPreimages PartialFunctionExtensionality
  MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableExtendedRationalRays MeasureStepIntegralIdentification MeasureDensity MeasureDensityUP
  MeasureBijectionIntegralTransport BorelRegularMeasureUP SummableRealFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  RearrangedPositiveDensityLaws ConvolutionClippedBound EuclideanConvolutionReflection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionClippedSections.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation ML := (@lebesgue_scalar_is_measure R).
Variables (f g low : E -> R) (t a K T : R).
Local Notation SF := (@oneil_1_2_rearrangement R E Leb f).
Local Notation SG := (@oneil_1_2_rearrangement R E Leb g).
Local Notation positive f := (@oneil_1_5_positive_rearranged_density R E Leb f).
Local Notation density f := (partial_function_total (fun x : R => (positive f x : extended_real_line R))).
Local Notation nu := (measure_with_density L (density g)).
Local Notation above := [set x : R | t < x].
Local Notation clip x := (Num.min a (f x)).
Local Notation clips := (partial_function_total (fun x : R =>
  ((if (0 < x)%R then Order.min a%:E (SF x) else 0)%E : extended_real_line R))).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation measured f := (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation real_measured f := (is_measure_measurable_function Leb
  (partial_function_total (f : E -> real_line_metric R))).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f t).

Theorem oneil_1_5_euclidean_clipped_section_bound :
  0 < t -> 0 <= a -> 0 <= T -> SF t=a%:E -> avg g=K%:E ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> levels f -> real_measured g ->
  (forall c, 0 < c -> (oneil_1_2_distribution Leb f c < +oo)%E) ->
  (forall s, 0 < s -> SG s \is a fin_num) ->
  is_measure_subset_integral nu above (partial_function_total (fun x : R => (SF x : extended_real_line R))) T%:E ->
  measured (fun x => clip x) ->
  (forall x, is_measure_integral Leb (real_total_integrand (fun y : E => clip y*g (x-y))) (low x)%:E) ->
  forall x, `|low x| <= (t*a)*K+T.
Proof.
move=> t0 a0 T0 quantile value_g f0 g0 levels_f measured_g finite_f finite_g tail measured_clip integral.
have levels_of (h : E -> real_line_metric R) : real_measured h -> levels h.
  move=> meas c.
  have open_abs : open [set z : real_line_metric R | c < `|z|].
    exact: ((@continuousP (real_line_metric R) (real_line_metric R) (fun u => `|u|)).1
      (ltac:(exact: norm_continuous)) _ (@open_gt R c)).
  have hpre := measurable_function_open_preimage meas open_abs.
  by rewrite partial_function_total_preimage in hpre.
have levels_g := levels_of g measured_g.
have g_density := @oneil_1_5_positive_rearranged_density_measurable R E Leb g LM levels_g.
have finite_density x : positive g x \is a fin_num.
  by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> //; exact: finite_g.
have density0 x : (0 <= positive g x)%E.
  by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _;
    [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have count_nu := @oneil_1_5_countably_measurable_finite_density R R L _ ML
  (borel_regular_is_regular ML (lebesgue_scalar_borel_regular R))
  (lebesgue_scalar_countably_measurable R) g_density density0 finite_density.
have f_density := @oneil_1_5_positive_rearranged_density_measurable R E Leb f LM levels_f.
have cap_eq (x : R) : (if (0 < x)%R then Order.min a%:E (SF x) else 0)%E=Order.min a%:E (positive f x).
  by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> // _; rewrite min_r ?lee_fin.
have measured_clips : is_measure_measurable_function L clips.
  have total : measure_almost_everywhere L (partial_function_domain clips).
    by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true ML.
  apply: (@measurable_extended_rational_upper_rays_iff R R L ML clips total).2=> b.
  rewrite partial_function_total_preimage.
  have same : (fun x : R => ((if (0 < x)%R then Order.min a%:E (SF x) else 0)%E : extended_real_line R)) @^-1`
      [set y | ((ratr b:R)%:E < y)%E] =
      (if (ratr b:R) < a then
        (fun x : R => (positive f x : extended_real_line R)) @^-1` [set y | ((ratr b:R)%:E < y)%E] else set0).
    apply/seteqP; split=> x; rewrite /preimage /mkset cap_eq lt_min lte_fin;
      by case: ifP=> hb; rewrite ?hb.
  rewrite same; case: ifP=> _; last exact: measure_measurable_empty ML.
  rewrite -partial_function_total_preimage.
  have total_f : measure_almost_everywhere L (partial_function_domain (density f)).
    by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true ML.
  exact: ((@measurable_extended_rational_upper_rays_iff R R L ML (density f) total_f).1 f_density b).
have data x : (forall y, 0 <= g (x-y)) /\ measured (fun y => g (x-y)) /\
    measure_countably_measurable (measure_with_density Leb (real_total_integrand (fun y => g (x-y)))) setT /\
    levels (fun y => g (x-y)) /\
    (forall b, oneil_1_2_distribution Leb (fun y => g (x-y)) b=oneil_1_2_distribution Leb g b) /\
    is_measure_integral Leb (real_total_integrand (fun y : E => clip y*g (x-y))) (low x)%:E.
  have refl_measured : real_measured (fun y => g (x-y)).
    have reflected := (@measure_bijection_measurable_iff R E E Leb Leb _ _
      (oneil_1_5_operand_reflection_bijection x) (real_line_metric R) _).2 measured_g.
    apply: (measurable_function_graph_equivalent _ reflected)=> y z.
    exact: partial_function_precompose_total.
  have refl_extended := @measurable_partial_real_embedding R E Leb LM _ refl_measured.
  split; first by move=> y; exact: g0.
  split; first exact refl_extended.
  split.
    pose gg := fun y : E => ((g (x-y))%:E : extended_real_line R).
    have same : real_total_integrand (fun y : E => g (x-y))=partial_function_total gg.
      by apply: partial_function_graph_extensionality=> y z; rewrite real_total_integrand_graph.
    rewrite same.
    have measured_gg : is_measure_measurable_function Leb (partial_function_total gg) by rewrite -same.
    exact: (@oneil_1_5_countably_measurable_finite_density R E Leb gg LM
      (borel_regular_is_regular LM (euclidean_lebesgue_borel_regular R m))
      (euclidean_lebesgue_countably_measurable R m) measured_gg
      (fun y => ltac:(by rewrite lee_fin; exact: g0)) (fun _ => isT)).
  split; first exact: levels_of _ refl_measured.
  split; last exact: integral x.
  exact: (@oneil_1_5_operand_reflection_distribution R m g x).
have constant : ((t*a)%:E*avg g+T%:E=((t*a)*K+T)%:E)%E by rewrite value_g -EFinM -EFinD.
apply: (@oneil_1_5_clipped_convolution_sections R E E Leb f g (fun x y => g (x-y)) low
  t a ((t*a)*K+T) T%:E LM t0 a0 (ltac:(by rewrite lee_fin)) quantile f0 levels_f finite_f g_density measured_clips
  count_nu tail constant measured_clip data).
Qed.

End EuclideanConvolutionClippedSections.
