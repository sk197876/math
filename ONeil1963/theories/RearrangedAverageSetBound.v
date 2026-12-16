(** O'Neil (1963), Lemma 1.4, pp. 130--131. The integral of
    the magnitude on a measurable set of measure at most t
    is bounded by the initial area t f**(t). Compare the
    level measures with the clipped distribution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  CountablyMeasurableUP CountablyMeasurableBasic MeasureIntegralUP MeasureIntegralComparison
  MeasureSubsetIntegral RestrictedIntegralIdentity PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci ExtendedRealOrderTopology SummableRealFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageLevels
  DistributionLayerIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageSetBound.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Variables (A : set X) (t : R).
Local Notation nu := (measure_restrict mu A).
Local Notation Leb := (@lebesgue_scalar_measure R).

Theorem oneil_1_4_rearranged_average_set_bound (a : \bar R) :
  is_measure mu -> measure_measurable mu A -> 0 < t -> (mu A <= t%:E)%E ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  is_measure_subset_integral mu A (real_total_integrand (fun x => `|f x|)) a ->
  (a <= t%:E * oneil_1_2_rearranged_average mu f t)%E.
Proof.
move=> measure_mu measurable_A t0 cap_A measured integral.
have measure_nu := measure_restrict_is_measure measure_mu A.
have finite_nu : (nu setT < +oo)%E.
  rewrite /measure_restrict setIT; exact: le_lt_trans cap_A (ltry _).
have count_nu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_nu) finite_nu.
have measured_nu v := measure_restrict_measurable A (measured v).
have integral_nu := (@restricted_integral_zero_extension_iff R X mu measure_mu A _ _ measurable_A).2 integral.
have layer := (@oneil_1_4_distribution_layer_integral R X nu f a measure_nu count_nu
  (fun v _ => measured_nu v)).1 integral_nu.
pose clipped v := (if 0 < v then Order.min t%:E (oneil_1_2_distribution mu f v) else 0%E : extended_real_line R).
pose local v := (if 0 < v then oneil_1_2_distribution nu f v else 0%E : extended_real_line R).
have clip_value := (@oneil_1_2_rearranged_average_from_distribution R X mu f t _ measure_mu measured t0).2 erefl.
have measure_Leb := lebesgue_scalar_is_measure R.
apply: (@measure_integral_monotone R R Leb measure_Leb (partial_function_total local) (partial_function_total clipped)
  _ _ layer clip_value).
apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
move=> v _; exists (local v),(clipped v); split; first reflexivity.
split; first reflexivity.
rewrite /local /clipped; case: ifP=> // v0.
rewrite le_min.
apply/andP; split.
- apply: le_trans _ cap_A.
  apply: (@measure_mono R X mu measure_mu)=> x [Ax _]; exact Ax.
apply: (@measure_mono R X mu measure_mu)=> x [_ high]; exact high.
Qed.

End RearrangedAverageSetBound.
