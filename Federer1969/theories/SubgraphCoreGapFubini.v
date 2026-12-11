(** Federer (1969), 4.5.9 (15), p. 493. Use the actual product
    measure on the strip between the approximate endpoints. The
    Borel-indicator specialization of (14) is its horizontal
    section integral. Fubini gives the integral of the lengths of
    the vertical sections. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology num_normedtype.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  LebesgueScalarMeasure EuclideanLebesgueBoxes TopologicalBorel
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality PartialFunctionBasic
  CountablyMeasurableUP CountablyMeasurableProduct CountablyMeasurableSubsets
  ProductMeasure ProductRectangleValue ProductSetFubini ProductSections
  SubgraphCoreGapInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreGapFubini.
Variable R : realType.
Variable X : choiceType.
Variable alpha : set X -> \bar R.
Hypothesis hAlpha : is_measure alpha.
Variables lam upper : X -> \bar R.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation prod := (product_measure hAlpha hLeb).
Local Notation hProd := (product_measure_is_measure hAlpha hLeb).

(** Source for [subgraph_core_gap_fubini]: the Fubini step from the
    horizontal section formula (14) to the extended gap integral
    (15) in Federer 4.5.9, p. 493. The first measure is the actual
    restriction of Hausdorff measure, supplied by the caller. *)
Theorem subgraph_core_gap_fubini (M : \bar R) :
  measure_countably_measurable alpha setT ->
  (forall c : R, measure_measurable alpha [set x | (c%:E < lam x)%E]) ->
  (forall c : R, measure_measurable alpha [set x | (upper x < c%:E)%E]) ->
  measure_almost_everywhere alpha [set x | (lam x < upper x)%E] ->
  is_measure_integral Leb (partial_function_total
    (fun s : R => alpha [set x |
      (lam x <= s%:E)%E /\ (s%:E <= upper x)%E])) M ->
  is_measure_integral alpha (partial_function_total
    (fun x => (upper x - lam x)%E)) M.
Proof.
move=> hSigma hLo hHi hStrict h14.
pose S := [set p : X * R |
  (lam p.1 <= (p.2)%:E)%E /\ ((p.2)%:E <= upper p.1)%E].
pose A q := [set x : X | ((ratr q : R)%:E < lam x)%E]
  `*` [set s : R | s < ratr q].
pose B q := [set x : X | (upper x < (ratr q : R)%:E)%E]
  `*` [set s : R | ratr q < s].
pose L := \bigcup_(q in [set: rat]) A q.
pose U := \bigcup_(q in [set: rat]) B q.
have eL : L = [set p : X * R | ((p.2)%:E < lam p.1)%E].
  apply/seteqP; split=> [[x s] [q _ [hq hs]]|[x s] hxs].
  - have hSq : (s%:E < (ratr q : R)%:E)%E by rewrite lte_fin.
    exact: lt_trans hSq hq.
  have [q [hLeft hRight]] := @extended_rationals_order_dense R s%:E (lam x) hxs.
  have hs : s < ratr q by move: hLeft; rewrite lte_fin.
  exists q; first exact: I.
  exact: (conj hRight hs).
have eU : U = [set p : X * R | (upper p.1 < (p.2)%:E)%E].
  apply/seteqP; split=> [[x s] [q _ [hq hs]]|[x s] hxs].
  - have hQs : ((ratr q : R)%:E < s%:E)%E by rewrite lte_fin.
    exact: lt_trans hq hQs.
  have [q [hLeft hRight]] :=
    @extended_rationals_order_dense R (upper x) s%:E hxs.
  have hs : ratr q < s by move: hRight; rewrite lte_fin.
  exists q; first exact: I.
  exact: (conj hLeft hs).
have eS : S = (~` L) `&` (~` U).
  rewrite eL eU; apply/seteqP; split=> p [h1 h2]; split=> /=.
  - by move=> hn; move: h1; rewrite leNgt hn.
  - by move=> hn; move: h2; rewrite leNgt hn.
  - rewrite leNgt; exact/negP.
  rewrite leNgt; exact/negP.
have hL : measure_measurable prod L.
  apply: (measure_measurable_countable_union hProd (countableP _))=> q _.
  apply: (product_measure_measurable_rectangle hAlpha hLeb _ _).1.
  - exact: hLo.
  apply: lebesgue_scalar_borel_measurable; apply: open_borel_set.
  exact: (@open_lt R (ratr q)).
have hU : measure_measurable prod U.
  apply: (measure_measurable_countable_union hProd (countableP _))=> q _.
  apply: (product_measure_measurable_rectangle hAlpha hLeb _ _).1.
  - exact: hHi.
  apply: lebesgue_scalar_borel_measurable; apply: open_borel_set.
  exact: (@open_gt R (ratr q)).
have hS : measure_measurable prod S.
  rewrite eS.
  exact: (@measure_measurable_intersection R (X * R)%type prod hProd
    (~` L) (~` U) (measure_measurable_complement hL)
    (measure_measurable_complement hU)).
have hAll := product_whole_countably_measurable hAlpha hLeb hSigma
  (lebesgue_scalar_countably_measurable R).
have hSC := measurable_subset_countably_measurable hProd hS (subsetT _) hAll.
have [_ [_ [hVert hHoriz]]] := @product_set_fubini R X R
  alpha Leb hAlpha hLeb S hSC.
have e := measure_integral_unique hHoriz h14.
rewrite e in hVert.
apply: (@measure_integral_almost_equal R X alpha hAlpha _ _ M hVert).
apply/(measure_almost_equal_total _ _ _).
apply: (measure_almost_everywhere_mono hAlpha _ hStrict)=> x hx.
exact: subgraph_core_gap_scalar_interval_length hx.
Qed.

End SubgraphCoreGapFubini.
