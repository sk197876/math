(** O'Neil (1963), Lemma 1.5, pp. 131--133. The low
    truncation of the convolution input is the sum of its
    bounded layers. In the nonnegative case the section
    integral is the integral of the weighted superlevel masses. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit CountablyMeasurableUP MeasureDensityUP MeasureDensity
  MeasureChangeOfDensity MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP PartialFunctionUP PartialFunctionBasic PartialDensityProduct
  RealTotalCharacteristicBounds SummableRealFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement DistributionLayerIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionClippedLayers.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f g : X -> R).
Variable u : R.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation clip x := (Num.min u (f x)).
Local Notation weight := (real_total_integrand g).
Local Notation nu := (measure_with_density mu weight).
Local Notation mass t := (nu [set x : X | (t < f x)%R]).
Local Notation levels := (fun t : R => (if (0 < t < u)%R then mass t else 0%E : \bar R)).

Theorem oneil_1_5_clipped_convolution_layers (a : \bar R) :
  is_measure mu -> 0 <= u -> (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function mu weight ->
  is_measure_measurable_function mu (real_total_integrand (fun x => clip x)) ->
  measure_countably_measurable nu setT ->
  (forall t, 0 <= t -> measure_measurable mu [set x : X | t < f x]) ->
  (is_measure_integral mu (real_total_integrand (fun x => clip x*g x)) a <->
   is_measure_integral Leb (partial_function_total levels) a).
Proof.
move=> measure_mu u0 f0 g0 measured_g measured_clip count_nu measured_f.
have g_nonnegative := @real_total_nonnegative_almost R X mu measure_mu g g0.
have measure_nu := @measure_with_density_is_measure R X mu measure_mu weight g_nonnegative.
have change_weight := @measure_density_integral_iff R X mu nu measure_mu weight
  (real_total_integrand (fun x => clip x)) (measure_with_density_laws mu weight)
  measured_g g_nonnegative measured_clip a.
have product x z : partial_function_graph (partial_density_product (real_total_integrand (fun x => clip x)) weight) x z <->
    partial_function_graph (real_total_integrand (fun x => clip x*g x)) x z.
  rewrite partial_density_product_graph real_total_integrand_graph.
  split.
  - move=> [v [w [hv [hw value]]]]; rewrite !real_total_integrand_graph in hv hw.
    by rewrite -hv -hw -EFinM in value.
  move=> <-; exists (clip x)%:E,(g x)%:E.
  by rewrite !real_total_integrand_graph -EFinM.
have clip0 x : 0 <= clip x by rewrite le_min u0 f0.
have set_clip t : [set x : X | t < `|clip x|] = if t < u then [set x : X | t < f x] else set0.
  apply/seteqP; split=> x; rewrite /mkset (ger0_norm (clip0 x)) lt_min;
    by case: (t < u)=> //=; firstorder.
have measured_levels t : 0 <= t -> measure_measurable nu [set x : X | t < `|clip x|].
  move=> t0; rewrite set_clip; case: (t < u).
  - exact: (@measure_with_density_measurable R X mu measure_mu weight _ g_nonnegative (measured_f t t0)).
  exact: measure_measurable_empty measure_nu.
have layer := @oneil_1_4_excess_layer_integral R X nu (fun x => clip x) 0 a measure_nu count_nu measured_levels (lexx 0).
have excess_value : (fun x => Num.max 0 (`|clip x| - 0)) = (fun x => clip x).
  by apply: funext=> x; rewrite subr0 (ger0_norm (clip0 x)) max_r.
have layer_value : (fun t : R => (if 0 < t then oneil_1_2_distribution nu (fun x => clip x) t else 0%E)) = levels.
  apply: funext=> t; rewrite /oneil_1_2_distribution set_clip.
  by case: (0 < t); case: (t < u)=> //; rewrite (measure_empty measure_nu).
rewrite excess_value layer_value in layer.
split.
- move=> integral; apply: layer.1; apply: change_weight.2.
  exact: (measure_integral_graph_equivalent (fun x z => iff_sym (product x z)) integral).
move=> integral; apply: (measure_integral_graph_equivalent product).
exact: (change_weight.1 (layer.2 integral)).
Qed.

End ConvolutionClippedLayers.
