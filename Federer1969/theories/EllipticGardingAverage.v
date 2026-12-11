(** Federer (1969), 5.2.3, p. 535: the averaged local
    coercivity inequality yields the global coefficient and
    the lower-order term in Gårding's inequality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralComparison MeasurableFunctionUP PartialFunctionUP
  ParameterizedIntegral RealTotalCharacteristicBounds SummableRealArithmetic SummableRealFunctionUP
  EllipticEnergyEstimates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section GardingAverage.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (f g : X -> X -> R) (err : X -> R).
Local Notation int := (fun (f : X -> R) (r : R) =>
  is_measure_integral mu (real_total_integrand f) r%:E).
Local Notation average := (fun (f : X -> X -> R) =>
  parameterized_integral mu (fun y => real_total_integrand (f y))).

(** Source for [elliptic_garding_from_averaged_energy]: the
    final averaging and coefficient rearrangement in Federer
    5.2.3, p. 535. The two averaged integral hypotheses refer
    to the exact parameterized integrals of 2.6.2(4). *)
Theorem elliptic_garding_from_averaged_energy (b a c M d P alpha epsilon u s : R) :
  is_measure_integral mu (average f) a%:E ->
  is_measure_integral mu (average g) s%:E ->
  int err (2 * alpha * P * epsilon^-1 ^+ 2 * u + d * s) ->
  (forall y, exists w z : R, int (f y) w /\ int (g y) z /\
    c * z - (c + M) * err y <= w) ->
  a <= b + d * s ->
  b + (c + M) * 2 * alpha * P * epsilon^-1 ^+ 2 * u >=
    (c - (c + M + 1) * d) * s.
Proof.
move=> hf hg hErr hLocal hUpper.
have hAll y : exists p : R * R,
    int (f y) p.1 /\ int (g y) p.2 /\ c * p.2 - (c + M) * err y <= p.1.
  have [w [z hw]] := hLocal y; by exists (w,z).
have [v hV] := choice hAll.
pose upper y := (v y).1.
pose lower y := (v y).2.
have hW : int upper a.
  apply: (@measure_integral_almost_equal R X mu hm _ _ _ hf).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> y _.
  exists (upper y)%:E; split; last by apply/real_total_integrand_graph.
  exact: (parameterized_integral_specification mu _ y (upper y)%:E).2 (hV y).1.
have hZ : int lower s.
  apply: (@measure_integral_almost_equal R X mu hm _ _ _ hg).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> y _.
  exists (lower y)%:E; split; last by apply/real_total_integrand_graph.
  exact: (parameterized_integral_specification mu _ y (lower y)%:E).2 (hV y).2.1.
have hLow := real_total_integral_subtract hm
  (real_total_integral_scale hm c hZ) (real_total_integral_scale hm (c + M) hErr).
have hComp := @measure_integral_monotone R X mu hm _ _ _ _ hLow hW.
have hOrder (x : X) : c * lower x - (c + M) * err x <= upper x := (hV x).2.2.
have hResult := hComp (@real_total_pointwise_order_almost R X mu hm _ _ hOrder).
rewrite lee_fin in hResult.
exact: (@garding_average_coercive_bound R b a c M d P alpha epsilon u s hUpper hResult).
Qed.
End GardingAverage.
