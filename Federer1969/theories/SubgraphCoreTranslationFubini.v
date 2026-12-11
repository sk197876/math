(** Federer (1969), 4.5.9, p. 487. A bound for the volume
    of overlap after each translation bounds the product of
    volumes by Fubini's theorem, 2.6.2(3), p. 115. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation EuclideanJointTranslationMeasurability
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureAlmostBasic
  MeasurePushforward ProductMeasure ProductSections ProductRectangleValue
  ProductSetFubini CountablyMeasurableSubsets CountablyMeasurableProduct
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral
  MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreTranslationFubini.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation P := (product_measure hm hm).
Local Notation chi A := (@CharacteristicFunction.value R X A).

(** Source for [subgraph_core_translation_fubini_window_bound]:
    use the two scalar section integrals of 2.6.2(3), p. 115,
    to bound the overlap when the translates are restricted to K.
    This is used in the relative volume estimate of 4.5.3, p. 476. *)
Theorem subgraph_core_translation_fubini_window_bound (A D K : set X)
    (a d k c : R) :
  measure_measurable L A -> measure_measurable L D ->
  measure_measurable L K -> L A = a%:E -> L K = k%:E ->
  (forall x, A x -> (d%:E <= L [set z | K z /\ D (x+z)%R])%E) ->
  (forall z, K z -> (L [set x | A x /\ D (x + z)%R] <= c%:E)%E) ->
  (L A * d%:E <= c%:E * L K)%E.
Proof.
move=> hA hD hK eA eK hLower hCap.
pose S : set (X * X) := (A `*` K) `&` [set p | D (p.1 + p.2)].
have hS : measure_measurable P S.
  apply: (measure_measurable_intersection (product_measure_is_measure hm hm)).
  - exact: (@product_measure_measurable_rectangle R X X L L hm hm A K hA hK).1.
  exact: euclidean_joint_translation_set_measurable hD.
have hSC := @measurable_subset_countably_measurable R
  [the choiceType of (X * X)%type] P (product_measure_is_measure hm hm)
  S setT hS (subsetT S)
  (@product_whole_countably_measurable R X X L L hm hm
    (euclidean_lebesgue_countably_measurable R n)
    (euclidean_lebesgue_countably_measurable R n)).
have [_ [_ [hVert hHoriz]]] := @product_set_fubini R X X L L hm hm S hSC.
have hChiA := @measure_characteristic_integral R X L hm A (chi A)
  (@CharacteristicFunction.laws R X A) hA.
rewrite eA in hChiA.
have hScaleA := @real_total_integral_scale R X L hm (chi A) a d hChiA.
have hProd : (L A * d%:E <= P S)%E.
  rewrite eA -EFinM mulrC.
  apply: (@measure_integral_monotone R X L hm _ _ _ _ hScaleA hVert).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (d * chi A x)%R%:E, (L (product_vertical_section S x)).
  split; first by rewrite real_total_integrand_graph.
  split; first by [].
  case: (pselect (A x)) => hx.
  - rewrite (characteristic_on_set (@CharacteristicFunction.laws R X A) hx)
      mulr1.
    have e : product_vertical_section S x = [set z | K z /\ D (x+z)].
      apply/seteqP; split=> z.
      + by move=> [[_ hz] hd]; split.
      by move=> [hz hd]; split=> //; split.
    by rewrite e; exact: hLower x hx.
  rewrite (characteristic_off_set (@CharacteristicFunction.laws R X A) hx)
    mulr0.
  exact: (@measure_nonnegative R X L hm (product_vertical_section S x)).
have hChiK := @measure_characteristic_integral R X L hm K (chi K)
  (@CharacteristicFunction.laws R X K) hK.
rewrite eK in hChiK.
have hScaleK := @real_total_integral_scale R X L hm (chi K) k c hChiK.
apply: le_trans hProd _.
rewrite eK -EFinM.
apply: (@measure_integral_monotone R X L hm _ _ _ _ hHoriz hScaleK).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)).
move=> z _.
exists (L (product_horizontal_section S z)), (c * chi K z)%R%:E.
split; first by [].
split; first by rewrite real_total_integrand_graph.
case: (pselect (K z)) => hz.
  rewrite (characteristic_on_set (@CharacteristicFunction.laws R X K) hz) mulr1.
  apply: (le_trans _ (hCap z hz)); apply: (measure_mono hm).
  by move=> x [[hx _] hd]; split.
have e : product_horizontal_section S z = set0.
  apply/seteqP; split=> x; last by [].
  by move=> [[_ hk] _]; apply: hz.
by rewrite e (measure_empty hm)
  (characteristic_off_set (@CharacteristicFunction.laws R X K) hz) mulr0.
Qed.

(** Source for [subgraph_core_translation_fubini_bound]:
    the translated overlap estimate for the two portions of
    a ball in the perimeter lower bound used in 4.5.9, p. 487. *)
Theorem subgraph_core_translation_fubini_bound (A D K : set X)
    (a d k c : R) :
  measure_measurable L A -> measure_measurable L D ->
  measure_measurable L K -> L A = a%:E -> L D = d%:E -> L K = k%:E ->
  (forall x y, A x -> D y -> K (y - x)) ->
  (forall z, K z -> (L [set x | A x /\ D (x + z)%R] <= c%:E)%E) ->
  (L A * L D <= c%:E * L K)%E.
Proof.
move=> hA hD hK eA eD eK hDiff hCap.
rewrite eD; apply: (@subgraph_core_translation_fubini_window_bound
  A D K a d k c hA hD hK eA eK _ hCap) => x hx.
have e : [set z | K z /\ D (x+z)] = euclidean_translation x @^-1` D.
  apply/seteqP; split=> z /=; rewrite /euclidean_translation.
  - by move=> [_].
  move=> hD'; split=> //.
  have h := hDiff x (x+z) hx hD'.
  by rewrite (addrC x z) addrK in h.
rewrite e.
change (d%:E <= measure_pushforward (euclidean_translation x) L D)%E.
by rewrite euclidean_lebesgue_translation_pushforward eD.
Qed.

End SubgraphCoreTranslationFubini.
