(** O'Neil (1963), Lemma 1.4, p. 131. Integrate the distribution
    of the clipped excess by applying Fubini to its subgraph. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype set_interval cardinality ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  CountablyMeasurableUP CountablyMeasurableSubsets CountablyMeasurableProduct ProductMeasure ProductSections
  ProductRectangleMeasurability ProductSetFubini ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality SummableRealFunctionUP
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistributionLayerIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation F b := ([set x : X | b < `|f x|]).
Local Notation levels u := (fun b : R => (if u < b then oneil_1_2_distribution mu f b else 0%E : extended_real_line R)).
Local Notation excess u := (fun x : X => Num.max 0 (`|f x| - u)).

Theorem oneil_1_4_excess_layer_integrals (u : R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, 0 <= b -> measure_measurable mu (F b)) ->
  0 <= u ->
  exists a : \bar R, is_measure_integral mu (real_total_integrand (excess u)) a /\
    is_measure_integral Leb (partial_function_total (levels u)) a.
Proof.
move=> measure_mu count_mu measured u0.
have measure_Leb := lebesgue_scalar_is_measure R.
pose product := product_measure measure_mu measure_Leb.
have measure_product := product_measure_is_measure measure_mu measure_Leb.
pose S := [set z : X * R | u < z.2 /\ z.2 < `|f z.1|].
have rectangles : S = \bigcup_(q : rat) (F (ratr q) `*` `]u,ratr q[%classic).
  apply/seteqP; split=> [[x b] [b0 below]|[x b] [q _ [above interval]]].
  - have h : (b%:E < (`|f x|)%:E)%E by rewrite lte_fin.
    have [q [bq qx]] := @extended_rationals_order_dense R _ _ h.
    rewrite lte_fin in bq qx.
    exists q=> //; split; first exact qx.
    by rewrite set_itvoo; apply/andP; split.
  move: interval; rewrite set_itvoo=> /andP[b0 bq].
  by split; first exact b0; exact: lt_trans bq above.
have measurable_S : measure_measurable product S.
  rewrite rectangles; apply: (measure_measurable_countable_union measure_product); first exact: countableP.
  move=> q _; case: (leP u (ratr q : R))=> uq.
  - apply: (@product_measure_rectangle_measurable R X R mu Leb measure_mu measure_Leb).
    + exact: measured (le_trans u0 uq).
    exact: lebesgue_scalar_open_interval_measurable.
  have empty : `]u,ratr q[%classic = (set0 : set R).
    rewrite set_itvoo; by apply/seteqP; split=> b // /andP[b0 bq]; move: (lt_trans (lt_trans b0 bq) uq); rewrite ltxx.
  by rewrite empty setX0; exact: measure_measurable_empty measure_product.
have countable_S : measure_countably_measurable product S.
  apply: (measurable_subset_countably_measurable measure_product measurable_S (subsetT S)).
  exact: (product_whole_countably_measurable measure_mu measure_Leb count_mu (lebesgue_scalar_countably_measurable R)).
have [_ [_ [by_x by_b]]] := @product_set_fubini R X R mu Leb measure_mu measure_Leb S countable_S.
have amass : is_measure_integral mu (real_total_integrand (excess u)) (product S).
  apply: (@measure_integral_almost_equal R X mu measure_mu _ _ _ by_x).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ (measure_almost_everywhere_true measure_mu)).
  move=> x _; exists (excess u x)%:E; split; last by rewrite real_total_integrand_graph.
  change (Leb (product_vertical_section S x) = (excess u x)%:E).
  have interval : product_vertical_section S x = `]u,`|f x: R|[%classic.
    rewrite set_itvoo; apply/seteqP; split=> b; [by move=> [ub bx]; apply/andP|by move=> /andP[ub bx]].
  rewrite interval.
  case: (leP u `|f x|)=> inside.
  - by rewrite lebesgue_scalar_open_interval // max_r ?subr_ge0.
  have empty : `]u,`|f x: R|[%classic = (set0 : set R).
    rewrite set_itvoo; by apply/seteqP; split=> b // /andP[ub bx]; move: (lt_trans (lt_trans ub bx) inside); rewrite ltxx.
  by rewrite empty (measure_empty measure_Leb) max_l ?subr_le0 ?ltW.
have bmass : is_measure_integral Leb (partial_function_total (levels u)) (product S).
  apply: (@measure_integral_almost_equal R R Leb measure_Leb _ _ _ by_b).
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> b _; exists (mu (product_horizontal_section S b)); split; first reflexivity.
  change (levels u b = mu (product_horizontal_section S b)).
  case: (ltP u b)=> b0.
  - have equal : product_horizontal_section S b = F b.
      by apply/seteqP; split=> x; [case|move=> upper; split].
    by rewrite equal; first [reflexivity | rewrite b0].
  have empty : product_horizontal_section S b = set0.
    by apply/seteqP; split=> x // [contra _]; move: contra; rewrite ltNge b0.
  by rewrite empty (measure_empty measure_mu); first [reflexivity | rewrite ltNge b0].
by exists (product S); split.
Qed.

Theorem oneil_1_4_excess_layer_integral (u : R) (a : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, 0 <= b -> measure_measurable mu (F b)) ->
  0 <= u ->
  (is_measure_integral mu (real_total_integrand (excess u)) a <->
    is_measure_integral Leb (partial_function_total (levels u)) a).
Proof.
move=> measure_mu count_mu measured u0.
have [b [amass bmass]] := oneil_1_4_excess_layer_integrals measure_mu count_mu measured u0.
split.
- move=> value; by rewrite -(measure_integral_unique amass value).
move=> value; by rewrite -(measure_integral_unique bmass value).
Qed.

Theorem oneil_1_4_distribution_layer_integral (a : \bar R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall b, 0 <= b -> measure_measurable mu (F b)) ->
  (is_measure_integral mu (real_total_integrand (fun x => `|f x|)) a <->
    is_measure_integral Leb (partial_function_total (levels 0)) a).
Proof.
move=> measure_mu count_mu measured.
have equal : (excess 0) = (fun x => `|f x|) by apply: funext=> x; rewrite subr0 max_r ?normr_ge0.
by have h := @oneil_1_4_excess_layer_integral 0 a measure_mu count_mu measured (lexx 0); rewrite equal in h.
Qed.

End DistributionLayerIntegral.
