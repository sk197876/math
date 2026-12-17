(** Federer (1969), 4.3.10, pp. 447–448: compare a
    constant test evaluation to the sum of the time
    integrals on each transverse slice of the midpoint
    ball, then integrate the constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureUpperIntegralScale
  MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral MeasureSubsetIntegralScale
  MeasureIntegralComparison MeasureSubsetConstantIntegral MeasureDensityNullSets MeasureConullZeroIntegral
  ExtendedRealOrderTopology ExtendedRealPartial PartialExtendedArithmetic PartialExtendedOrderLoci
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialFunctionPostcomposition MeasurableExtendedScale
  SliceHolderSubsetArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_holder_subset_scale_partial]: 2.4.4(3),
    p. 82, and 2.4.10, p. 85, for the factor in Federer
    4.3.10, pp. 447–448, including a zero Lipschitz bound. *)
Local Lemma slice_holder_subset_scale_partial (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A : set X)
    (u : partial_function X (extended_real_line R)) c a :
  0 <= c -> is_measure_subset_integral mu A u a ->
  is_measure_subset_integral mu A (partial_extended_function_scale c u) (c%:E*a)%E.
Proof.
move=> hc hu.
case: (ltP 0 c)=> hc0; first exact: measure_subset_integral_positive_scale hm hc0 hu.
have hcZ : c = 0 by apply/eqP; rewrite eq_le hc0 hc.
rewrite hcZ mul0e.
apply: (measure_almost_zero_integral hm).
apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain hu.1))=> x [b hb].
pose S := partial_extended_function_scale 0 u.
change (partial_function_graph (partial_function_zero_extension 0%E A S) x 0%E).
case: (pselect (A x))=> hx; last by apply/partial_function_zero_extension_off.
apply: (@partial_function_zero_extension_on X _ 0%E A S x 0%E hx).2.
exists b; split.
- exact: (@partial_function_zero_extension_on X _ 0%E A u x b hx).1 hb.
- by rewrite mul0e.
Qed.

(** Source for [slice_holder_constant_from_average]: Federer
    4.3.10, p. 448, adds the estimates for the two endpoints.
    Apply 2.4.4(5), p. 82, before dividing by the measure
    of the midpoint ball. *)
Lemma slice_holder_constant_from_average (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A : set X)
    (f g : partial_function X (extended_real_line R)) a b c p :
  measure_measurable mu A -> adde_def a b -> 0 <= c -> 0 <= p ->
  is_measure_subset_integral mu A f a -> is_measure_subset_integral mu A g b ->
  (forall x u v, A x -> partial_function_graph f x u -> partial_function_graph g x v ->
    (p%:E <= c%:E*(u+v))%E) ->
  (p%:E*mu A <= c%:E*(a+b))%E.
Proof.
move=> hA hab hc hp hf hg hPoint.
have hAdd := slice_holder_subset_add hm hf hg hab.
have hBoth := slice_holder_subset_scale_partial hm hc hAdd.
have hP := measure_nonnegative_constant_subset_integral hm hA
  (ltac:(by rewrite lee_fin) : (0 <= p%:E)%E).
apply: (measure_integral_monotone hm hP hBoth).
apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain hAdd.1))=> x [w hw].
case: (pselect (A x))=> hx.
- have /partial_extended_function_add_graph [u [v [hu [hv he]]]] :=
    (@partial_function_zero_extension_on X _ 0%E A
      (partial_extended_function_add f g) x w hx).1 hw.
  have hw' : w = (u+v)%E.
    rewrite /extended_add in he; by case: ifP he=> // _ [->].
  exists p%:E, (c%:E*w)%E; split.
  + by apply/partial_function_zero_extension_on.
  + split; last by rewrite hw'; exact: hPoint x u v hx hu hv.
    apply/partial_function_zero_extension_on=> //.
    exists w; split=> //.
    exact: (@partial_function_zero_extension_on X _ 0%E A
      (partial_extended_function_add f g) x w hx).1 hw.
- exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_off.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_off.
Qed.
