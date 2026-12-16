(** Zygmund (1959), volume I, Chapter I, (9.16).
    The weighted Hardy proof differentiates the actual primitive
    F(x) = integral from 0 to x of f. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension
  SubsetIntegralNullReplacement NullSubsetIntegral SummableRealFunctionUP SummablePrimitiveAbsoluteContinuity SummablePrimitiveDifferentiation
  RealAbsoluteContinuityUP RealCurveDerivativeUP LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyPrimitiveDerivative.
Variables (R : realType) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation C t := (`[0,t]%classic : set R).
Local Notation I t := (`]0,t]%classic : set R).
Local Notation g := (real_total_integrand f).

Theorem zygmund_I_9_16_primitive_derivative (b : R) :
  0 <= b -> F 0=0 ->
  (forall t, 0 < t -> t <= b -> is_measure_subset_integral L (I t) g (F t)%:E) ->
  is_absolutely_continuous_real_curve F 0 b /\
  measure_almost_everywhere_on L (C b) [set t | has_real_curve_derivative F t (f t)].
Proof.
move=> b0 F0 prefix.
have same t x : ~ ([set (0:R)] x) -> I t x <-> C t x.
  move=> off; have x0 : x != 0 by apply/eqP.
  rewrite set_itvoc set_itvcc; split=> /andP[lower upper]; apply/andP; split=> //.
  - exact: ltW lower.
  by rewrite lt_neqAle eq_sym x0 lower.
have closed t : 0 <= t -> t <= b -> is_measure_subset_integral L (C t) g (F t)%:E.
  move=> t0 tb; case: (ltP 0 t)=> ht.
  - exact: (@subset_integral_null_replacement R R L g (I t) (C t) [set (0:R)] (F t)%:E LM
      (lebesgue_scalar_singleton 0) (same t) (prefix t ht tb)).
  have zero : t=0 by apply/eqP; rewrite eq_le ht t0.
  rewrite zero F0.
  apply: (@null_target_subset_integral R R L g (C 0) LM).
  by rewrite lebesgue_scalar_segment ?lexx // subrr.
pose gb := partial_function_zero_extension (0 : extended_real_line R) (C b) g.
have summable : is_measure_summable L gb by exists (F b); exact: closed b b0 (lexx b).
have agree t : 0 <= t -> t <= b -> is_measure_subset_integral L (C t) gb (F t)%:E.
  move=> t0 tb; apply: (@measure_integral_graph_equivalent R R L _ _ _ _ (closed t t0 tb))=> x y.
  case: (pselect (C t x))=> tx.
  - have bx : C b x.
      by move: tx; rewrite !set_itvcc=> /andP[lower upper]; apply/andP; split; last exact: le_trans upper tb.
    by rewrite !(partial_function_zero_extension_on _ _ _ tx) /gb (partial_function_zero_extension_on _ _ _ bx).
  by rewrite !(partial_function_zero_extension_off _ _ _ tx).
split; first exact: (@summable_primitive_absolute_continuity R gb F 0 b summable agree).
have derivative := @summable_primitive_derivative_almost_everywhere R gb F 0 b summable agree.
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (measure_almost_everywhere_mono LM _ ((measure_almost_everywhere_on_implication _ _ _).1 derivative))=> x hx bx.
have [v [diff value]] := hx bx.
have equal := (real_total_integrand_graph f x v%:E).1 ((partial_function_zero_extension_on _ _ _ bx).1 value).
change (has_real_curve_derivative F x (f x)).
by rewrite (EFin_inj equal).
Qed.

End WeightedHardyPrimitiveDerivative.
