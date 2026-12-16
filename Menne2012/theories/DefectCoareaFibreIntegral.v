(** Menne (2012), proof of 5.7(7), p. 31.
    Integrate the upper bounds Q and Q-1 on the
    two subsets of the base. The actual fibre
    integral is extended-real-valued, including
    at exceptional fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison PartialExtendedOrderLoci
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  SummableRealFunctionUP SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_defect_coarea_fibre_integral_bound (R : realType) (Y : choiceType)
    (lambda : set Y -> \bar R) (Q : nat) (W full short : set Y)
    (count : Y -> \bar R) (a : \bar R) (h l : R) :
  is_measure lambda -> (0 < Q)%N ->
  lambda full = h%:E -> lambda short = l%:E ->
  measure_measurable lambda full -> measure_measurable lambda short ->
  is_measure_subset_integral lambda W (partial_function_total count) a ->
  measure_almost_everywhere_on lambda W [set y |
    (count y <= ((Q%:R : R) * (@CharacteristicFunction.value R Y full y) +
      ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y short y))%:E)%E] ->
  (a <= ((Q%:R : R) * h + ((Q%:R : R)-1) * l)%:E)%E.
Proof.
move=> measure_lambda positive_Q mass_full mass_short meas_full meas_short integral_count bound_count.
pose cf := @CharacteristicFunction.value R Y full.
pose cs := @CharacteristicFunction.value R Y short.
pose q : R := Q%:R.
pose bound y := q * cf y + (q-1) * cs y.
have law_full := @CharacteristicFunction.laws R Y full.
have law_short := @CharacteristicFunction.laws R Y short.
have integral_full := @measure_characteristic_integral R Y lambda measure_lambda full cf law_full meas_full.
have integral_short := @measure_characteristic_integral R Y lambda measure_lambda short cs law_short meas_short.
change (is_measure_integral lambda (real_total_integrand cf) (lambda full)) in integral_full.
change (is_measure_integral lambda (real_total_integrand cs) (lambda short)) in integral_short.
rewrite mass_full in integral_full.
rewrite mass_short in integral_short.
have integral_bound : is_measure_integral lambda (real_total_integrand bound) (q * h + (q-1) * l)%:E.
  exact: (real_total_integral_add measure_lambda
    (real_total_integral_scale measure_lambda q integral_full)
    (real_total_integral_scale measure_lambda (q-1) integral_short)).
have bound0 y : 0 <= bound y.
  have zero_q : 0 <= q by rewrite /q ler0n.
  have one_q : 0 <= q-1 by rewrite subr_ge0 /q ler1n.
  have characteristic0 E x : 0 <= @CharacteristicFunction.value R Y E x.
    have law := @CharacteristicFunction.laws R Y E.
    case: (pselect (E x))=> hx.
    - by rewrite (characteristic_on_set law hx) ler01.
    - by rewrite (characteristic_off_set law hx).
  exact: addr_ge0 (mulr_ge0 zero_q (characteristic0 _ _))
    (mulr_ge0 one_q (characteristic0 _ _)).
apply: (@measure_integral_monotone R Y lambda measure_lambda _ _ _ _ integral_count integral_bound).
have bound_implication := (measure_almost_everywhere_on_implication _ _ _).1 bound_count.
apply: (measure_almost_everywhere_mono measure_lambda _ bound_implication)=> y hy.
case: (pselect (W y))=> hyW.
- exists (count y), (bound y)%:E; split.
  + by apply/(partial_function_zero_extension_on _ _ _ hyW).
  + rewrite real_total_integrand_graph; split; first by [].
    exact: hy hyW.
- exists 0%E, (bound y)%:E; split.
  + by apply/(partial_function_zero_extension_off _ _ _ hyW).
  + by rewrite real_total_integrand_graph lee_fin bound0.
Qed.
