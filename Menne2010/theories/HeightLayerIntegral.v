(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398.
    Integrating the strict superlevel masses compares the height
    integrals. Federer 2.6.2 applied to the region between height
    zero and the nonnegative function gives the layer integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets set_interval cardinality functions reals constructive_ereal topology.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureSplit MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureUpperIntegralMonotone
  MeasureTotalPositiveScale PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci SummableRealFunctionUP
  CountablyMeasurableUP CountablyMeasurableSubsets CountablyMeasurableProduct LebesgueScalarMeasure EuclideanLebesgueBoxes
  ProductMeasure ProductSections ProductRectangleMeasurability ProductSetFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LayerIntegral.
Variables (R : realType) (X : choiceType).
Local Notation Y := (real_line_metric R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Variable mu : set X -> \bar R.
Hypothesis measure_mu : is_measure mu.
Hypothesis countable_mu : measure_countably_measurable mu setT.
Variable f : X -> R.
Hypotheses (nonnegative : forall x, 0 <= f x)
  (levels : forall t : R, 0 < t -> measure_measurable mu [set x | t < f x]).

(** The layer integral used to pass from the superlevel comparisons
    to the Lq estimates in (6). The height function can already include
    a positive power. *)
Theorem menne_nonnegative_layer_integral a :
  is_measure_integral mu (real_total_integrand f) a ->
  is_measure_integral Leb (partial_function_total
    (fun t : Y => (if 0 < t then mu [set x | t < f x] else 0%E : extended_real_line R))) a.
Proof.
move=> f_int.
have measure_L := lebesgue_scalar_is_measure R.
pose rho := product_measure measure_mu measure_L.
pose A := [set z : X * Y | 0 < z.2 /\ z.2 < f z.1].
pose I (q : rat) := [set t : Y | 0 < t /\ t < @ratr R q].
have A_E : A = \bigcup_(q : rat) ([set x | (@ratr R q) < f x] `*` I q).
  apply/seteqP; split=> [[x t] [t0 tf]|[x t] [q _ [hq [t0 tq]]]].
  - have [q /andP [tq qf]] := rat_in_itvoo tf.
    by exists q.
  - by split=> //; exact: lt_trans tq hq.
have measure_rho := product_measure_is_measure measure_mu measure_L.
have measurable_A : measure_measurable rho A.
  rewrite A_E; apply: (measure_measurable_countable_union measure_rho); first exact: countableP.
  move=> q _; case: (ltP 0 (ratr q : R))=> [q0|q0].
  - have -> : I q = `]0, (ratr q : R)[%classic.
      rewrite set_itvoo; apply/seteqP; split=> t.
      + by move=> ht; apply/andP; exact: ht.
      + by move/andP.
    apply: (@product_measure_rectangle_measurable R X [the choiceType of Y] mu Leb measure_mu measure_L).
    + exact: levels _ q0.
    + exact: (@lebesgue_scalar_open_interval_measurable R 0 (ratr q)).
  - have empty : I q = set0.
      by apply/seteqP; split=> t // [t0 tq]; move: (lt_le_trans (lt_trans t0 tq) q0); rewrite ltxx.
    by rewrite empty setX0; exact: measure_measurable_empty measure_rho.
have countable_A : measure_countably_measurable rho A.
  apply: (measurable_subset_countably_measurable measure_rho measurable_A (subsetT A)).
  exact: (product_whole_countably_measurable measure_mu measure_L countable_mu
    (lebesgue_scalar_countably_measurable R)).
have [_ [_ [horizontal vertical]]] := @product_set_fubini R X [the choiceType of Y]
  mu Leb measure_mu measure_L A countable_A.
have length x : Leb (product_vertical_section A x) = (f x)%:E.
  have -> : product_vertical_section A x = `]0, f x[%classic.
    rewrite set_itvoo; apply/seteqP; split=> t.
    - by move=> ht; apply/andP; exact: ht.
    - by move/andP.
  by rewrite lebesgue_scalar_open_interval // subr0.
have eq_integral : is_measure_integral mu (real_total_integrand f) (rho A).
  apply: (measure_integral_almost_equal measure_mu horizontal).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
  move=> x _; exists (f x)%:E; split.
  - exact: length x.
  - by apply/real_total_integrand_graph.
have mass := measure_integral_unique eq_integral f_int.
rewrite -mass.
apply: (measure_integral_almost_equal measure_L vertical).
apply: (measure_almost_everywhere_mono measure_L _ (measure_almost_everywhere_true measure_L)).
move=> t _; exists (mu (product_horizontal_section A t)); split; first by [].
change ((if 0 < t then mu [set x | t < f x] else 0%E) = mu (product_horizontal_section A t)).
case: (ltP 0 t)=> ht.
- congr (mu _); by apply/seteqP; split=> x //; move=> [_ hx].
- have -> : product_horizontal_section A t = set0.
    by apply/seteqP; split=> x // [t0 _]; move: (lt_le_trans t0 ht); rewrite ltxx.
  by rewrite (measure_empty measure_mu).
Qed.

End LayerIntegral.
