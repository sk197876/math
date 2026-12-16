(** Menne (2012), proof of 5.7(7), p. 31. In equal
    dimensions the inner integral in Federer 3.2.22(3)
    is the sum of the natural multiplicity on the fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HausdorffMeasure HausdorffCountingMeasure CountingMeasure RectifiableSetUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral MeasureApproximateJacobian
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialMappingMultiplicity PartialZeroExtension
  ParameterizedIntegral PartialMetricLipschitz RectifiableCoareaIntegrands
  RectifiableWeightedCoareaProfile MappingMultiplicity SummableRealFunctionUP.
From Menne2012 Require Import NaturalFibreMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectWeightedCoarea.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).
Variables (A : set X) (W : set Y) (p : X -> Y) (g : X -> nat) (j : X -> R).
Local Notation f := (partial_function_source_restrict A (partial_function_total p)).
Local Notation weight := (fun x : X => ((g x)%:R : R)).
Local Notation h := (partial_function_source_restrict A (real_total_integrand weight)).
Local Notation fibres := (@menne_natural_fibre_sum R X Y p A g).

Theorem menne_defect_weighted_coarea :
  is_measure_m_rectifiable HX m A -> measure_measurable HX A ->
  is_measure_m_rectifiable HY m W -> measure_measurable HY W ->
  (exists L, @is_partial_metric_lipschitz_bound R X Y f L) ->
  (forall x, A x -> W (p x)) ->
  is_measure_integrable (measure_restrict HX A) (real_total_integrand weight) ->
  measure_almost_everywhere_on HX A
    [set x | partial_function_graph (measure_approximate_jacobian (measure_restrict HX A) m m f)
      x (j x)] ->
  exists a,
    is_measure_integral (measure_restrict HX A) (real_total_integrand (fun x => weight x * j x)) a /\
    is_measure_subset_integral HY W (partial_function_total fibres) a.
Proof.
move=> rectifiable_A measurable_A rectifiable_W measurable_W lipschitz sub_W
  integrable_weight jacobian_graph.
have domain_f : partial_function_domain f = A.
  by rewrite partial_function_source_restrict_domain partial_function_total_domain setIT.
have range_f : partial_function_range f `<=` W.
  by move=> y [x [hx <-]]; exact: sub_W.
have [a [source target]] := @rectifiable_weighted_coarea_profile R m n m m A W f weight j
  (leqnn m) rectifiable_A measurable_A rectifiable_W measurable_W domain_f lipschitz range_f
  integrable_weight jacobian_graph.
exists a; split=> //.
apply: (measure_integral_graph_equivalent _ target)=> y v.
have fibre_graph t z :
    partial_function_graph (rectifiable_coarea_fibre_integral m m f h) t z <->
    fibres t = z.
  rewrite /rectifiable_coarea_fibre_integral parameterized_integral_specification subnn.
  have count_measure : @hausdorff_measure R X 0 = @counting_measure R X.
    by apply: funext=> B; exact: hausdorff_zero_counting_measure.
  rewrite count_measure.
  have fibre_value : partial_mapping_fibre f t = mapping_fibre p A t by [].
  rewrite fibre_value.
  have counting := @menne_natural_fibre_counting_integral R X Y p A g t.
  have graph x b :
      partial_function_graph
        (real_total_integrand (fun x : X => if `[< mapping_fibre p A t x >] then weight x else 0)) x b <->
      partial_function_graph
        (partial_function_zero_extension (0 : extended_real_line R) (mapping_fibre p A t) h) x b.
    rewrite real_total_integrand_graph.
    case: (asboolP (mapping_fibre p A t x))=> hf.
    - rewrite (@partial_function_zero_extension_on X (extended_real_line R) 0
        (mapping_fibre p A t) h x b hf) partial_function_source_restrict_graph
        real_total_integrand_graph.
      by split=> [e|[_ e]]=> //; split; first exact hf.1.
    - rewrite (@partial_function_zero_extension_off X (extended_real_line R) 0
        (mapping_fibre p A t) h x b hf).
      by split=> e; exact: esym e.
  have fibre_integral := measure_integral_graph_equivalent graph counting.
  split.
  - move=> hi; exact: measure_integral_unique fibre_integral hi.
  - by move=> <-.
rewrite !partial_function_zero_extension_graph fibre_graph.
by [].
Qed.

End DefectWeightedCoarea.
