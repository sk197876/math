(** Zygmund (1959), volume I, Chapter I, (9.16).
    The weighted input integral is finite on each positive piece
    and bounded by the energy on the positive half-line. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealPower ExtendedRealOrderTopology MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureSubsetIntegral MeasureAbsoluteSummability MeasurableZeroExtension MeasurableGraphEquivalence
  PartialFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialZeroExtension
  SummableRealFunctionUP TotalScalarCutoff DisjointScalarCutoffSeries RealTotalCharacteristicBounds LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyInputRestriction.
Variables (R : realType) (r s : R) (f : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation A := (fun t => real_power t s*real_power (f t) r).
Local Notation C S := (total_scalar_cutoff S A).
Local Notation F S := (real_total_integrand (C S)).

Theorem zygmund_I_9_16_finite_input_restriction (S : set R) (u : R) :
  measure_measurable L S -> S `<=` P ->
  is_measure_integral L (F P) u%:E ->
  exists v : R, is_measure_subset_integral L S (real_total_integrand A) v%:E /\ 0 <= v <= u.
Proof.
move=> measured_S inside integral_full.
have A0 t : 0 <= A t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have C0 S' t : 0 <= C S' t := nonnegative_scalar_cutoff S' A0 t.
have graph t z : partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R) S (F P)) t z <->
    partial_function_graph (F S) t z.
  case: (pselect (S t))=> at_t.
  - by rewrite partial_function_zero_extension_on // !real_total_integrand_graph
      (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (inside t at_t)).
  rewrite partial_function_zero_extension_off // real_total_integrand_graph (total_scalar_cutoff_off _ at_t).
  by split=> eq; exact: esym eq.
have measured := measurable_function_graph_equivalent graph
  (@measurable_zero_extension R R (extended_real_line R) L LM 0%E S (F P) measured_S integral_full.1).
have bound t : C S t <= C P t.
  case: (pselect (S t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (inside t at_t)).
  by rewrite (total_scalar_cutoff_off _ at_t); exact: C0.
have majorant : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (F S)) (F P)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|C S t|)%:E,(C P t)%:E; split.
  - exists (C S t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin (ger0_norm (C0 S t)); exact: bound.
have [v integral_v] := (@measure_dominated_summable R R L LM _ _ measured (ex_intro _ u integral_full) majorant).1.
exists v; split.
  apply: (measure_integral_graph_equivalent _ integral_v)=> t z.
  exact: iff_sym (@total_scalar_cutoff_integrand_graph R R S A t z).
apply/andP; split.
- have nonnegative := @real_total_nonnegative_almost R R L LM _ (C0 S).
  have hlo := @measure_lower_integral_nonnegative R R L LM _ nonnegative.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) integral_v.2.2) lee_fin in hlo.
rewrite -lee_fin; apply: (@measure_integral_monotone R R L LM _ _ _ _ integral_v integral_full).
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
exists (C S t)%:E,(C P t)%:E; by rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //; exact: bound.
Qed.

End WeightedHardyInputRestriction.
