(** O'Neil (1963), Lemma 1.5, equation (1.7), p. 133.
    Apply the support estimate of Lemma 1.4 to each level of
    the low truncation, then integrate the level estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import MeasureUP MeasureBasic CountablyMeasurableUP
  MeasureDensityUP MeasureDensity MeasureDensityNullSets DerivationIntegral
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension RealTotalCharacteristicBounds SummableRealFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageSetBound
  ConvolutionClippedLayers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionWeightedLevels.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f g : X -> R).
Variable u : R.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation weight := (real_total_integrand g).
Local Notation nu := (measure_with_density mu weight).
Local Notation S v := [set x : X | (v < f x)%R].
Local Notation mass v := (mu (S v)).
Local Notation level v := (mass v * oneil_1_2_rearranged_average mu g (fine (mass v)))%E.
Local Notation upper := (fun v : R => (if (0 < v < u)%R then level v else 0%E : \bar R)).
Local Notation clip x := (Num.min u (f x)).

Theorem oneil_1_5_clipped_convolution_layer_bound (a b : \bar R) :
  is_measure mu -> 0 <= u -> (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function mu weight ->
  is_measure_measurable_function mu (real_total_integrand (fun x => clip x)) ->
  measure_countably_measurable nu setT ->
  (forall v, 0 <= v -> measure_measurable mu (S v)) ->
  (forall v, 0 < v -> (mass v < +oo)%E) ->
  (forall v, measure_measurable mu [set x : X | v < `|g x|]) ->
  is_measure_integral mu (real_total_integrand (fun x => clip x*g x)) a ->
  is_measure_integral Leb (partial_function_total upper) b ->
  (a <= b)%E.
Proof.
move=> measure_mu u0 f0 g0 measured_g measured_clip count_nu measured_f finite_f levels_g low integral_upper.
have point v : 0 < v -> (nu (S v) <= level v)%E.
  move=> v0.
  case: (eqVneq (mass v) 0%E)=> [zero|nonzero].
  - have h := @measure_density_null_set R X mu nu measure_mu weight (S v)
      (measure_with_density_laws mu weight) zero.
    by rewrite h zero mul0e.
  have m0 : (0 < mass v)%E by rewrite lt_def nonzero (measure_nonnegative measure_mu).
  have fin : mass v \is a fin_num by rewrite ge0_fin_numE ?ltW //; exact: finite_f.
  have eq := fineK fin.
  have fine0 : 0 < fine (mass v) by move: m0; rewrite -eq lte_fin.
  have measured := measured_f v (ltW v0).
  have positive := @real_total_nonnegative_almost R X mu measure_mu g g0.
  have I := @nonnegative_density_subset_integral R X mu weight (S v) measure_mu measured_g positive measured.
  have same : (fun x => `|g x|) = g by apply: funext=> x; rewrite ger0_norm.
  rewrite -eq.
  apply: (@oneil_1_4_rearranged_average_set_bound R X mu g (S v) (fine (mass v)) (nu (S v))
    measure_mu measured fine0 _ levels_g).
  - by rewrite eq.
  by rewrite same.
have I := (@oneil_1_5_clipped_convolution_layers R X mu f g u a
  measure_mu u0 f0 g0 measured_g measured_clip count_nu measured_f).1 low.
have measure_Leb := lebesgue_scalar_is_measure R.
apply: (@measure_integral_monotone R R Leb measure_Leb _ _ _ _ I integral_upper).
apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
move=> v _; exists (if (0 < v < u)%R then nu (S v) else 0%E), (upper v).
split; first by [].
split; first by [].
rewrite /upper; case e: (0 < v < u)=> //.
exact: point (andP e).1.
Qed.

End ConvolutionWeightedLevels.
