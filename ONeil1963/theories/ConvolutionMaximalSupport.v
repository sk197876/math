(** O'Neil (1963), Lemma 1.4(1), p. 131. Integrating a
    section over the support of the bounded input costs at
    most the initial rearrangement area. The resulting
    pointwise bound survives maximal rearrangement. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic CountablyMeasurableUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  SummableRealFunctionUP LatticeL1ApproximationLaws.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping RearrangedAverageSetBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionMaximalSupport.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (g : X -> R) (h : Y -> R).

Lemma oneil_1_4_maximal_rearrangement_bounded (t D : R) :
  is_measure nu -> measure_countably_measurable nu setT ->
  (forall z, measure_measurable nu [set y | z < `|h y|]) ->
  0 < t -> 0 <= D -> (forall y, `|h y| <= D) ->
  (oneil_1_2_rearranged_average nu h t <= D%:E)%E.
Proof.
move=> measure_nu count_nu measured t0 D0 bound.
have zero := @real_total_zero_integral R Y nu measure_nu.
have excess_zero : is_measure_integral nu (real_total_integrand (fun y => Num.max 0 (`|h y| - D))) 0%E.
  apply: (measure_integral_graph_equivalent _ zero)=> y z.
  by rewrite !real_total_integrand_graph max_l ?subr_le0.
have cap := @oneil_1_4_rearranged_average_excess_upper R Y nu h t D 0%E
  measure_nu count_nu measured t0 D0 excess_zero.
have finite_t : t%:E \is a fin_num by [].
have positive_t : (0 < t%:E)%E by rewrite lte_fin.
by rewrite adde0 EFinM (lee_pmul2l finite_t positive_t) in cap.
Qed.

Theorem oneil_1_4_maximal_convolution_support (E : set X) (G : Y -> X -> R) (s t A W : R) :
  is_measure mu -> is_measure nu -> measure_countably_measurable nu setT ->
  measure_measurable mu E -> (mu E <= s%:E)%E ->
  (forall z, measure_measurable nu [set y | z < `|h y|]) ->
  0 < s -> 0 < t -> 0 <= A -> 0 <= W ->
  (s%:E*oneil_1_2_rearranged_average mu g s = W%:E)%E ->
  (forall y z, measure_measurable mu [set x | z < `|G y x|]) ->
  (forall y z, oneil_1_2_distribution mu (G y) z = oneil_1_2_distribution mu g z) ->
  (forall y, exists a : R, is_measure_subset_integral mu E (real_total_integrand (fun x => `|G y x|)) a%:E /\
    `|h y| <= A*a) ->
  (oneil_1_2_rearranged_average nu h t <= A%:E*s%:E*oneil_1_2_rearranged_average mu g s)%E.
Proof.
move=> measure_mu measure_nu count_nu measured_E E_mass measured_h s0 t0 A0 W0 average_g
  measured_sections distributions sections.
have same y : oneil_1_2_rearranged_average mu (G y) s = oneil_1_2_rearranged_average mu g s.
  rewrite /oneil_1_2_rearranged_average.
  have star_eq : oneil_1_2_rearrangement mu (G y) = oneil_1_2_rearrangement mu g.
    have same_distribution : oneil_1_2_distribution mu (G y) = oneil_1_2_distribution mu g.
      by apply: funext=> r; exact: (distributions y r).
    by apply: funext=> r; rewrite /oneil_1_2_rearrangement same_distribution.
  by rewrite star_eq.
have bound y : `|h y| <= A*W.
  have [a [integral le_h]] := sections y.
  have upper := @oneil_1_4_rearranged_average_set_bound R X mu (G y) E s a%:E measure_mu
    measured_E s0 E_mass (measured_sections y) integral.
  rewrite same average_g lee_fin in upper.
  exact: le_trans le_h (@ler_wpM2l R A A0 _ _ upper).
rewrite -muleA average_g -EFinM.
exact: (@oneil_1_4_maximal_rearrangement_bounded t (A*W)
  measure_nu count_nu measured_h t0 (mulr_ge0 A0 W0) bound).
Qed.

End ConvolutionMaximalSupport.
