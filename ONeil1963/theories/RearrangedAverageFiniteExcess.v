(** O'Neil (1963), Lemmas 1.4 and 1.5. A finite maximal
    rearrangement gives a finite quantile and a summable
    excess above that quantile. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import CountablyMeasurableUP MeasureUP MeasureBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  PartialFunctionUP MeasureNonnegativeLowerIntegral MeasureIntegralBounds MeasureIntegralUniqueness RealTotalCharacteristicBounds
  SummableRealFunctionUP LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement DistributionLayerIntegral RearrangedAverage
  RearrangedAverageLevels RearrangedClipping.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageFiniteExcess.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (t M : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation star := (oneil_1_2_rearrangement mu f t).
Local Notation average := (oneil_1_2_rearranged_average mu f t).
Local Notation dist := (oneil_1_2_distribution mu f).
Local Notation majorant b := (if 0 < b then Order.min t%:E (dist b) else 0%E).
Local Notation tail u b := (if u < b then dist b else 0%E).
Local Notation excess u := (fun x => Num.max 0 (`|f x| - u)).

Theorem oneil_1_4_finite_quantile_and_excess :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall z, measure_measurable mu [set x | z < `|f x|]) ->
  0 < t -> (average <= M%:E)%E ->
  exists u w : R, 0 <= u /\ star=u%:E /\ 0 <= w /\
    is_measure_integral mu (real_total_integrand (excess u)) w%:E.
Proof.
move=> measure_mu count_mu levels t0 bound.
have star0 := oneil_1_2_rearrangement_nonnegative mu f t.
have star_top := le_lt_trans (oneil_1_2_rearrangement_below_average mu f t0) (le_lt_trans bound (ltry M)).
have finite_star : star \is a fin_num by rewrite (ge0_fin_numE star0).
pose u := fine star.
have u0 := fine_ge0 star0.
have quantile := esym (fineK finite_star).
have [a [int_excess int_tail]] := @oneil_1_4_excess_layer_integrals R X mu f u measure_mu count_mu
  (fun b _ => levels b) u0.
have envelope := (@oneil_1_2_rearranged_average_from_distribution R X mu f t _ measure_mu levels t0).2 erefl.
have LM := lebesgue_scalar_is_measure R.
have tail_le : (a <= t%:E*average)%E.
  apply: (@measure_integral_monotone R R Leb LM _ _ _ _ int_tail envelope).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
  exists (tail u x),(majorant x); split; first by [].
  split; first by [].
  change ((tail u x <= majorant x)%E).
  case: (ltP u x)=> above.
  - have pos := le_lt_trans u0 above.
    have cap := (@oneil_1_4_cap_at_rearrangement_value R X mu f t u x measure_mu (ltW pos) quantile).2 above.
    by rewrite pos cap.
  case: ifP=> xp; last exact: lexx _.
  by rewrite le_min lee_fin (ltW t0) (measure_nonnegative measure_mu).
have t_nonneg : (0 <= t%:E)%E by rewrite lee_fin ltW.
have a_top : (a < +oo)%E.
  apply: (le_lt_trans (le_trans tail_le (lee_wpmul2l t_nonneg bound))).
  by rewrite -EFinM ltry.
have nonnegative := @real_total_nonnegative_almost R X mu measure_mu (excess u)
  (ltac:(by move=> x; rewrite le_max lexx)).
have a0 := @measure_lower_integral_nonnegative R X mu measure_mu _ nonnegative.
rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_excess.2.2) in a0.
have finite_a : a \is a fin_num by rewrite (ge0_fin_numE a0).
exists u,(fine a); split=> //; split=> //; split; first exact: fine_ge0 a0.
by rewrite fineK.
Qed.

End RearrangedAverageFiniteExcess.
