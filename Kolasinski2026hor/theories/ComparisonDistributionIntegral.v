(** Kolasiński, Corollary 9.4. Integrate the superlevel measure
    inequality by taking sections of the positive subgraphs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  CountablyMeasurableUP CountablyMeasurableSubsets CountablyMeasurableProduct
  ProductMeasure ProductSections ProductRectangleMeasurability ProductSetFubini
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasurableRealPairs
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureIntegralUniqueness SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistributionIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis measure_mu : is_measure mu.
Hypothesis countable_mu : measure_countably_measurable mu setT.
Variable f : X -> R.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation product := (product_measure measure_mu measure_Leb).
Local Notation region := [set p : X * R | 0 < p.2 < f p.1].
Local Notation levels := (fun t : R => if 0 < t then mu [set x | t < f x] else 0%E).

Theorem mk2_9_4_integral_of_superlevel_masses :
  (forall x, 0 <= f x) -> (forall t, measure_measurable mu [set x | t < f x]) ->
  exists a, is_measure_integral mu (real_total_integrand f) a /\
    is_measure_integral Leb (partial_function_total levels) a.
Proof.
move=> nonnegative measurable_levels.
have decomposition : region = \bigcup_(q : rat)
    ([set x | (ratr q : R) < f x] `*` `]0,(ratr q : R)[).
  apply/seteqP; split=> [[x t] /andP[t0 tf]|[x t] [q _ [xq tq]]].
  - have [q [tq qf]] := real_rationals_order_dense tf.
    exists q=> //; split; first exact qf.
    change (t \in `]0,(ratr q : R)[).
    by rewrite in_itv /= t0 tq.
  change (is_true (t \in `]0,(ratr q : R)[)) in tq.
  move: tq; rewrite in_itv /= => /andP[t0 tq].
  by rewrite /region /mkset /= t0 (lt_trans tq xq).
have measured : measure_measurable product region.
  rewrite decomposition.
  apply: (@measure_measurable_countable_union R (X*R)%type rat product
    (product_measure_is_measure measure_mu measure_Leb) setT _ (countableP _))=> q _.
  exact: (@product_measure_rectangle_measurable R X R mu Leb measure_mu measure_Leb
    [set x | (ratr q : R) < f x] `]0,(ratr q : R)[ (measurable_levels _)
    (@lebesgue_scalar_open_interval_measurable R 0 (ratr q))).
have countable_region : measure_countably_measurable product region.
  have whole := @product_whole_countably_measurable R X R mu Leb measure_mu measure_Leb countable_mu
    (lebesgue_scalar_countably_measurable R).
  exact: (@measurable_subset_countably_measurable R (X*R)%type product
    (product_measure_is_measure measure_mu measure_Leb) region setT measured (fun _ _ => Logic.I) whole).
have [_ [_ [vertical horizontal]]] := @product_set_fubini R X R mu Leb measure_mu measure_Leb region countable_region.
exists (product region); split.
- refine (@measure_integral_graph_equivalent R X mu _ (real_total_integrand f) _ _ vertical).
  move=> x a; rewrite real_total_integrand_graph.
  have section_E : product_vertical_section region x = [set t : R | t \in `]0,f x[].
    apply/seteqP; split=> t.
    - change (0 < t < f x -> t \in `]0,f x[).
      by rewrite in_itv.
    change (t \in `]0,f x[ -> 0 < t < f x).
    by rewrite in_itv.
  change (Leb (product_vertical_section region x) = a <-> (f x)%:E = a).
  have length := @lebesgue_scalar_open_interval R 0 (f x) (nonnegative x).
  change (Leb [set t : R | t \in `]0,f x[] = (f x-0)%:E) in length.
  by rewrite section_E length subr0.
refine (@measure_integral_graph_equivalent R R Leb _ (partial_function_total levels) _ _ horizontal).
move=> t a.
change (mu (product_horizontal_section region t) = a <->
  (if 0 < t then mu [set x | t < f x] else 0%E) = a).
case: (boolP (0 < t))=> t0.
- rewrite ?t0.
  have -> : product_horizontal_section region t = [set x | t < f x].
    by apply/seteqP; split=> x; rewrite /product_horizontal_section /region /mkset /= t0.
  by [].
rewrite ?(negbTE t0).
have -> : product_horizontal_section region t = set0.
  by apply/seteqP; split=> x; rewrite /product_horizontal_section /region /mkset /= (negbTE t0).
by rewrite (measure_empty measure_mu).
Qed.

End DistributionIntegral.

Theorem mk2_9_4_integral_comparison_from_superlevels (R : realType) (X Y : choiceType)
    (mu : set X -> \bar R) (nu : set Y -> \bar R) (f : X -> R) (g : Y -> R) a b :
  is_measure mu -> is_measure nu -> measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  (forall x, 0 <= f x) -> (forall y, 0 <= g y) ->
  (forall t, measure_measurable mu [set x | t < f x]) ->
  (forall t, measure_measurable nu [set y | t < g y]) ->
  is_measure_integral mu (real_total_integrand f) a -> is_measure_integral nu (real_total_integrand g) b ->
  (forall t : R, 0 < t -> (mu [set x | (t < f x)%R] <= nu [set y | (t < g y)%R])%E) -> (a <= b)%E.
Proof.
move=> measure_mu measure_nu countable_mu countable_nu f0 g0 f_measurable g_measurable f_integral g_integral comparison.
have [a' [f' af]] := @mk2_9_4_integral_of_superlevel_masses R X mu measure_mu countable_mu f f0 f_measurable.
have [b' [g' bg]] := @mk2_9_4_integral_of_superlevel_masses R Y nu measure_nu countable_nu g g0 g_measurable.
rewrite (measure_integral_unique f_integral f') (measure_integral_unique g_integral g').
apply: (measure_integral_monotone (lebesgue_scalar_is_measure R) af bg).
rewrite /measure_almost_everywhere.
apply: (measure_null_subset (lebesgue_scalar_is_measure R) _
  (measure_empty (lebesgue_scalar_is_measure R)))=> t missing.
exfalso; apply: missing.
case: (boolP (0<t))=> t0.
- exists (mu [set x | t < f x]), (nu [set y | t < g y]); split.
  - by change ((if 0 < t then mu [set x | t < f x] else 0%E) = mu [set x | t < f x]); rewrite t0.
  split; last exact: comparison t0.
  by change ((if 0 < t then nu [set y | t < g y] else 0%E) = nu [set y | t < g y]); rewrite t0.
exists 0%E, 0%E; split.
- by change ((if 0 < t then mu [set x | t < f x] else 0%E) = 0%E); rewrite (negbTE t0).
split; last exact: lexx.
by change ((if 0 < t then nu [set y | t < g y] else 0%E) = 0%E); rewrite (negbTE t0).
Qed.
