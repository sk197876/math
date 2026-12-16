(** O'Neil (1963), Definition 1.2, p. 130. The area under the
    decreasing rearrangement on (0,t) is the integral of the
    distribution clipped at t. Both computations use the same
    subgraph and Federer's product measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype set_interval cardinality ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureCountableClosure
  MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere CountablyMeasurableUP CountablyMeasurableBasic
  CountablyMeasurableSubsets CountablyMeasurableProduct ProductMeasure ProductSections ProductRectangleMeasurability
  ProductSetFubini ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralAlmostEquality RestrictedUpperIntegral
  MeasureSubsetIntegral LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedDistribution RearrangedAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageLevels.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation star := (@oneil_1_2_rearrangement R X mu f).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Variable t : R.
Local Notation I := (`]0,t[%classic).
Local Notation nu := (measure_restrict Leb I).
Local Notation levels := (fun a : R => (if 0 < a then Order.min t%:E (distribution a) else 0%E : extended_real_line R)).

Theorem oneil_1_2_rearranged_average_from_distribution (a : \bar R) :
  is_measure mu -> (forall v, measure_measurable mu [set x | v < `|f x|]) -> 0 < t ->
  is_measure_integral Leb (partial_function_total levels) a <->
  a = (t%:E * oneil_1_2_rearranged_average mu f t)%E.
Proof.
move=> measure_mu measurable t0.
have measure_Leb := lebesgue_scalar_is_measure R.
have measure_nu := measure_restrict_is_measure measure_Leb I.
pose product := product_measure measure_nu measure_Leb.
have measure_product := product_measure_is_measure measure_nu measure_Leb.
pose S := [set z : R * R | 0 < z.1 /\ 0 < z.2 /\ (z.2%:E < star z.1)%E].
pose F (b : R) := [set s : R | 0 < s /\ (b%:E < star s)%E].
have rectangle : S = \bigcup_(q : rat) (F (ratr q) `*` `]0,ratr q[%classic).
  apply/seteqP; split=> [[s b] [s0 [b0 bs]]|[s b] [q _ [[s0 qs] interval_b]]].
  - have [q [bq qs]] := @extended_rationals_order_dense R _ _ bs.
    exists q=> //; split; first by split.
    by rewrite set_itvoo; apply/andP; move: bq; rewrite lte_fin.
  split; first exact s0.
  move: interval_b; rewrite set_itvoo=> /andP[b0 bq]; split=> //.
  apply: lt_trans _ qs; by rewrite lte_fin.
have measurable_S : measure_measurable product S.
  rewrite rectangle; apply: (measure_measurable_countable_union measure_product); first exact: countableP.
  move=> q _; case: (leP 0 (ratr q : R))=> q0.
  - apply: (@product_measure_rectangle_measurable R R R nu Leb measure_nu measure_Leb).
    + exact: (measure_restrict_measurable I (@oneil_1_2_rearranged_superlevel_measurable R X mu f (ratr q) measure_mu measurable q0)).
    exact: lebesgue_scalar_open_interval_measurable.
  have empty : `]0,ratr q[%classic = (set0 : set R).
    rewrite set_itvoo; by apply/seteqP; split=> s // /andP[s0 sq]; move: (lt_trans (lt_trans s0 sq) q0); rewrite ltxx.
  by rewrite empty setX0; exact: measure_measurable_empty measure_product.
have finite_nu : (nu setT < +oo)%E.
  by rewrite /measure_restrict setIT lebesgue_scalar_open_interval ?ltW // subr0 ltry.
have count_nu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_nu) finite_nu.
have count_S : measure_countably_measurable product S.
  apply: (measurable_subset_countably_measurable measure_product measurable_S (subsetT S)).
  exact: (product_whole_countably_measurable measure_nu measure_Leb count_nu (lebesgue_scalar_countably_measurable R)).
have [_ [_ [horizontal vertical]]] := @product_set_fubini R R R nu Leb measure_nu measure_Leb S count_S.
pose fg := partial_function_total (fun s : R => (star s : extended_real_line R)).
have star_value : is_measure_integral nu fg (product S).
  apply: (@measure_integral_almost_equal R R nu measure_nu _ _ _ horizontal).
  apply: (@restricted_almost_everywhere_iff R R Leb I _).2.
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> s _; rewrite set_itvoo=> /andP[s0 _].
  exists (star s); split; last reflexivity.
  change (Leb (product_vertical_section S s) = star s).
  have same : product_vertical_section S s = [set b : R | 0 < b /\ (b%:E < star s)%E].
    by apply/seteqP; split=> b; [move=> [_ h]|move=> h; split].
  by rewrite same oneil_1_2_initial_interval // oneil_1_2_rearrangement_nonnegative.
have levels_value : is_measure_integral Leb (partial_function_total levels) (product S).
  apply: (@measure_integral_almost_equal R R Leb measure_Leb _ _ _ vertical).
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> b _; exists (nu (product_horizontal_section S b)); split; first reflexivity.
  change (levels b = nu (product_horizontal_section S b)).
  case: (ltP 0 b)=> b0.
  - rewrite /measure_restrict [I `&` _]setIC.
    have same : product_horizontal_section S b `&` I = [set s : R | 0 < s /\ s < t /\ (b%:E < star s)%E].
      rewrite set_itvoo; apply/seteqP; split=> s.
      + by move=> [[s0 [_ star_s]] /andP[_ st]]; split; [|split].
      by move=> [s0 [st star_s]]; split; [split; [|split]|apply/andP].
    rewrite same.
    have clipped := @oneil_1_2_truncated_rearranged_distribution R X mu f b t measure_mu measurable (ltW b0) (ltW t0).
    rewrite clipped.
    by first [reflexivity | rewrite b0].
  have empty : product_horizontal_section S b = set0.
    by apply/seteqP; split=> s // [_ [contra _]]; move: contra; rewrite ltNge b0.
  by rewrite empty (measure_empty measure_nu); first [reflexivity | rewrite ltNge b0].
have upper := measure_upper_integral_unique (measure_upper_integral_specification _ _) star_value.2.1.
have restricted := @restricted_upper_integral_zero_extension R R Leb measure_Leb I fg
  (@lebesgue_scalar_open_interval_measurable R 0 t).
have product_value : product S = (t%:E * oneil_1_2_rearranged_average mu f t)%E.
  by rewrite /oneil_1_2_rearranged_average -/fg /measure_subset_upper_integral -restricted upper muleA
    -EFinM mulfV ?gt_eqF // mul1e.
split; first by move=> integral; rewrite -(measure_integral_unique levels_value integral).
by rewrite -product_value=> ->.
Qed.

End RearrangedAverageLevels.
