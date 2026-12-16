(** O'Neil (1963), Lemma 1.4, p. 131. At the rearrangement value,
    split the area of the initial interval into a rectangle and the
    integral of the unclipped excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralAddition MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureIntegralComparison
  MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialExtendedArithmetic PartialExtendedOrderLoci ExtendedRealPartial ExtendedRealOrderTopology
  SummableRealFunctionUP CharacteristicFunctionUP CharacteristicFunctionSealed MeasureExtendedCharacteristicIntegral
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageLevels
  RearrangedClipping DistributionLayerIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageClipping.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Variables (t u : R).
Local Notation I := (`]0,u[%classic).
Local Notation characteristic := (@CharacteristicFunction.value R R I).
Local Notation rectangle b := ((t%:E * (characteristic b)%:E)%E : extended_real_line R).
Local Notation excess := (fun x : X => Num.max 0 (`|f x| - u)).
Local Notation tail b := ((if u < b then distribution b else 0%E) : extended_real_line R).
Local Notation clipped b := ((if 0 < b then Order.min t%:E (distribution b) else 0%E) : extended_real_line R).

Local Notation envelope b := ((rectangle b + tail b)%E : extended_real_line R).

Lemma oneil_1_4_rectangle_and_excess (w : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, measure_measurable mu [set x | b < `|f x|]) ->
  0 < t -> 0 <= u ->
  is_measure_integral mu (real_total_integrand excess) w ->
  is_measure_integral Leb (partial_function_total (fun b => envelope b)) ((t*u)%:E+w)%E.
Proof.
move=> measure_mu count_mu measured t0 u0 excess_value.
have measure_Leb := lebesgue_scalar_is_measure R.
have I_measurable := @lebesgue_scalar_open_interval_measurable R 0 u.
have rect_value : is_measure_integral Leb (partial_function_total (fun b => rectangle b)) (t*u)%:E.
  have tE : (0 <= t%:E)%E by rewrite lee_fin ltW.
  have mass := @measure_nonnegative_extended_characteristic_integral R R Leb measure_Leb I characteristic t%:E
    (@CharacteristicFunction.laws R R I) I_measurable tE.
  by rewrite lebesgue_scalar_open_interval ?subr0 // -EFinM in mass.
have tail_value : is_measure_integral Leb (partial_function_total (fun b => tail b)) w.
  exact: (@oneil_1_4_excess_layer_integral R X mu f u w measure_mu count_mu (fun b _ => measured b) u0).1 excess_value.
have finite_plus (c : R) (b : \bar R) : extended_add c%:E b = Some (c%:E+b)%E.
  by case: b.
have I_sum := @measure_integral_add R R Leb measure_Leb _ _ (t*u)%:E w _ rect_value tail_value (finite_plus _ _).
apply: (measure_integral_graph_equivalent _ I_sum)=> b y.
split.
- move/partial_extended_function_add_graph=> [a [c [ha [hc he]]]].
  change (rectangle b = a) in ha; change (tail b = c) in hc.
  change (envelope b = y).
  by rewrite -ha -hc -EFinM finite_plus in he; case: he.
move=> <-; apply/partial_extended_function_add_graph.
by exists (rectangle b), (tail b); split=> //.
Qed.

Theorem oneil_1_4_rearranged_average_excess_upper (w : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, measure_measurable mu [set x | b < `|f x|]) ->
  0 < t -> 0 <= u ->
  is_measure_integral mu (real_total_integrand excess) w ->
  (t%:E * oneil_1_2_rearranged_average mu f t <= (t*u)%:E+w)%E.
Proof.
move=> measure_mu count_mu measured t0 u0 excess_value.
have measure_Leb := lebesgue_scalar_is_measure R.
have I_sum := @oneil_1_4_rectangle_and_excess w measure_mu count_mu measured t0 u0 excess_value.
have value := (@oneil_1_2_rearranged_average_from_distribution R X mu f t _ measure_mu measured t0).2 erefl.
apply: (@measure_integral_monotone R R Leb measure_Leb _ _ _ _ value I_sum).
have almost : measure_almost_everywhere Leb (~` [set u]) by rewrite /measure_almost_everywhere setCK lebesgue_scalar_singleton.
apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ almost).
move=> b distinct; exists (clipped b),(envelope b); split; first reflexivity.
split; first reflexivity.
case: (pselect (0 < b))=> positive.
- case: (pselect (u < b))=> [above|not_above].
  + have outside : ~ I b.
      rewrite set_itvoo; move=> /andP[_ bu].
      by move: (lt_trans bu above); rewrite ltxx.
    by rewrite positive above (characteristic_off_set (@CharacteristicFunction.laws R R I) outside)
      mule0 add0e ge_min lexx orbT.
  have below : b < u by rewrite lt_neqAle; apply/andP; split; [apply/eqP|rewrite leNgt; apply/negP].
  have inside : I b by rewrite set_itvoo; apply/andP; split.
  have no_above : ~~ (u < b) by apply/negP.
  by rewrite positive (negbTE no_above) (characteristic_on_set (@CharacteristicFunction.laws R R I) inside)
    mule1 adde0 ge_min lexx.
have no_pos : ~~ (0 < b) by apply/negP.
have outside : ~ I b by rewrite set_itvoo; move=> /andP[pos _]; move: pos; rewrite (negbTE no_pos).
have no_above : ~~ (u < b) by apply/negP=> above; exact: positive (le_lt_trans u0 above).
by rewrite (negbTE no_pos) (negbTE no_above)
  (characteristic_off_set (@CharacteristicFunction.laws R R I) outside) mule0 adde0.
Qed.

Theorem oneil_1_4_rearranged_average_clipping (w : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, measure_measurable mu [set x | b < `|f x|]) ->
  0 < t -> 0 <= u -> oneil_1_2_rearrangement mu f t = u%:E ->
  is_measure_integral mu (real_total_integrand excess) w ->
  (t%:E * oneil_1_2_rearranged_average mu f t = (t*u)%:E+w)%E.
Proof.
move=> measure_mu count_mu measured t0 u0 quantile excess_value.
have measure_Leb := lebesgue_scalar_is_measure R.
have I_sum := @oneil_1_4_rectangle_and_excess w measure_mu count_mu measured t0 u0 excess_value.
have sum_values b : b <> u -> ((rectangle b + tail b)%E = clipped b).
  move=> distinct.
  have cap := @oneil_1_4_cap_at_rearrangement_value R X mu f t u b measure_mu.
  case: (pselect (u < b))=> [above|not_above].
  - have pos := le_lt_trans u0 above.
    have outside : ~ I b by rewrite set_itvoo; move=> /andP[_ bu]; move: (lt_trans bu above); rewrite ltxx.
    have value := (cap (ltW pos) quantile).2 above.
    by rewrite (characteristic_off_set (@CharacteristicFunction.laws R R I) outside) mule0 add0e pos above value.
  have bu : b < u by rewrite lt_neqAle; apply/andP; split; [apply/eqP|rewrite leNgt; apply/negP].
  have off : ~~ (u < b) by apply/negP.
  case: (pselect (0 < b))=> [pos|not_pos].
  - have inside : I b by rewrite set_itvoo; apply/andP; split.
    have value := (cap (ltW pos) quantile).1 bu.
    by rewrite (characteristic_on_set (@CharacteristicFunction.laws R R I) inside) mule1 (negbTE off) adde0 pos value.
  have no_pos : ~~ (0 < b) by apply/negP.
  have outside : ~ I b by rewrite set_itvoo; move=> /andP[pos _]; move: pos; rewrite (negbTE no_pos).
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R R I) outside) mule0 (negbTE off) add0e (negbTE no_pos).
have clipped_value : is_measure_integral Leb (partial_function_total (fun b => clipped b)) ((t*u)%:E+w)%E.
  apply: (@measure_integral_almost_equal R R Leb measure_Leb _ _ _ I_sum).
  have almost : measure_almost_everywhere Leb (~` [set u]) by rewrite /measure_almost_everywhere setCK lebesgue_scalar_singleton.
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ almost).
  move=> b different; exists (clipped b); split; last reflexivity.
  by change (envelope b = clipped b); exact: sum_values.
exact: esym ((@oneil_1_2_rearranged_average_from_distribution R X mu f t _ measure_mu measured t0).1 clipped_value).
Qed.

End RearrangedAverageClipping.
