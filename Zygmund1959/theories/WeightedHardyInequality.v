(** Zygmund (1959), volume I, Chapter I, (9.16).
    Weighted Hardy's inequality for the actual integral
    F(x) = integral from 0 to x of f. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower ConjugateExponents
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureSubsetIntegral PartialFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding
  MeasurableAlmostModification RestrictedFunctionMeasurability RestrictedAlmostEverywhere
  TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff DisjointScalarCutoffSeries SummableRealFunctionUP
  RealTotalCharacteristicBounds LebesgueScalarMeasure EuclideanLebesgueBoxes.
From Zygmund1959 Require Import WeightedHardyActualPrimitive WeightedHardyInputRestriction WeightedHardyMeasurability
  WeightedHardyPrefixes WeightedHardyPrimitiveMeasurable WeightedHardyOutputRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyInequality.
Variables (R : realType) (r s : R) (f : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation a n := ((n.+2%:R:R)^-1).
Local Notation b n := (n.+2%:R:R).
Local Notation C n := (`[a n,b n]%classic : set R).
Local Notation I x := (`]0,x]%classic : set R).
Local Notation Z x := (`[0,x]%classic : set R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation energy := (fun t => real_power t s*real_power (f t) r).
Local Notation output F := (fun t => real_power t (s-r)*real_power (F t) r).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M mu f := (@is_measure_measurable_function R R [the topologicalType of scalar] mu (total_scalar_function f)).
Local Notation J S f v := (is_measure_subset_integral L S (real_total_integrand f) v%:E).

Theorem zygmund_I_9_16_weighted_hardy (A : R) :
  1 < r -> s < r-1 -> (forall t, 0 <= f t) -> M L f ->
  is_measure_integral L (real_total_integrand (total_scalar_cutoff P energy)) A%:E ->
  exists F : R -> R, F 0 = 0 /\ (forall t, 0 < t -> J (I t) f (F t)) /\
    exists v : R, J P (output F) v /\ 0 <= v /\ v <= real_power (r/(r-1-s)) r*A.
Proof.
move=> r1 s_max f0 measurable_f weighted.
have r0 := lt_trans ltr01 r1.
have q0 := lt_trans ltr01 (finite_conjugate_exponent_strict r1).
have energy0 t : 0 <= energy t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have nonnegative := @real_total_nonnegative_almost R R L LM _ (nonnegative_scalar_cutoff P energy0).
have hlo := @measure_lower_integral_nonnegative R R L LM _ nonnegative.
have A0 : 0 <= A.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) weighted.2.2) lee_fin in hlo.
have prefix_data t : exists z : R*R, 0 < t ->
    0 <= z.1 /\ 0 <= z.2 /\ J (Z t) (total_scalar_cutoff P energy) z.1 /\ J (I t) f z.2 /\
    `|z.2| <= real_power z.1 r^-1*real_power (p^-1*real_power t p) q^-1.
  case: (ltP 0 t)=> t0.
  - have [u [v data]] := @zygmund_I_9_16_prefix_from_weighted_input R r s f t A
      r1 s_max t0 f0 measurable_f weighted.
    by exists (u,v).
  by exists (0,0).
have [values value] := choice prefix_data.
pose F t := if 0 < t then (values t).2 else 0.
have F_origin : F 0 = 0 by rewrite /F ltxx.
have F0 t (t0 : 0 < t) : 0 <= F t by rewrite /F t0; exact: (value t t0).2.1.
have primitive t (t0 : 0 < t) : J (I t) f (F t).
  by rewrite /F t0; exact: (value t t0).2.2.2.1.
have prefix_bound t (t0 : 0 < t) :
    0 <= (values t).1 /\ J (Z t) (total_scalar_cutoff P energy) (values t).1 /\
    `|F t| <= real_power (values t).1 r^-1*real_power (p^-1*real_power t p) q^-1.
  by rewrite /F t0; have [u0 [_ [int_u [_ norm_bound]]]] := value t t0; split=> //; split.
have input_power_measured := @zygmund_I_9_16_nonnegative_power_measurable R r f r0 f0 measurable_f.
have input_measured := @zygmund_I_9_16_weighted_measurable R s _ input_power_measured.
have output_measured := @zygmund_I_9_16_positive_primitive_output_measurable R f F F_origin primitive r s r0 F0.
have output_embedded : is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff P (output F))).
  have embedding := measurable_total_real_embedding LM (total_scalar_real_measurable LM output_measured).
  apply: (measurable_function_graph_equivalent _ embedding)=> t z.
  by rewrite real_total_integrand_graph.
have a0 n : 0 < a n by rewrite invr_gt0 ltr0n.
have ab n : a n <= b n.
  have one_b : 1 < b n by change (is_true ((1%:R:R) < b n)); rewrite ltr_nat.
  have low : a n < (1:R)^-1 by rewrite (@ltf_pV2 R _ _ (lt_trans ltr01 one_b) ltr01).
  by rewrite invr1 in low; exact: ltW (lt_trans low one_b).
have included n : C n `<=` P.
  move=> t; rewrite set_itvcc=> /andP[at_a _]; exact: lt_le_trans (a0 n) at_a.
have input_int n := @zygmund_I_9_16_finite_input_restriction R r s f (C n) A
  (lebesgue_scalar_segment_measurable _ _) (included n) weighted.
have output_int n := @zygmund_I_9_16_finite_output_restriction R r s f F (a n) (b n)
  r1 s_max (a0 n) (ab n) F_origin F0 primitive.
have [u int_u] := choice input_int.
have [d int_d] := choice output_int.
have local_root n (g : R -> R) (k : R) :
    0 < k -> (forall t, 0 <= g t) -> M L (total_scalar_cutoff P g) ->
    M (measure_restrict L (C n)) (fun t => real_power (g t) k).
  move=> k0 g0 measured_g.
  have cut := @zygmund_I_9_16_nonnegative_power_measurable R k _ k0 (nonnegative_scalar_cutoff P g0) measured_g.
  have restricted := @measurable_function_for_restricted_measure R R [the topologicalType of scalar] L LM (C n) _ cut.
  apply: (@measurable_function_almost_equal R R [the topologicalType of scalar] _
    (measure_restrict_is_measure LM (C n)) _ _ restricted).
  apply/(@restricted_almost_everywhere_iff R R L (C n) _).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _ Ct.
  exists (real_power (g t) k); split; last by [].
  change (real_power (total_scalar_cutoff P g t) k = real_power (g t) k).
  by rewrite (total_scalar_cutoff_on _ (included n t Ct)).
have intervals n : 0 <= u n <= A /\ 0 <= d n /\ J (C n) energy (u n) /\ J (C n) (output F) (d n) /\
    M (measure_restrict L (C n)) (fun t => real_power (energy t) r^-1) /\
    M (measure_restrict L (C n)) (fun t => real_power (output F t) q^-1).
  have [hu range] := int_u n; have [d0 hd] := int_d n.
  split=> //; split=> //; split=> //; split=> //; split.
  - by apply: local_root input_measured; [rewrite invr_gt0|exact: energy0].
  apply: local_root output_measured; first by rewrite invr_gt0.
  by move=> t; exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
exists F; split=> //; split; first exact primitive.
apply: (@zygmund_I_9_16_actual_primitive_bound R r s A f F u d (fun t => (values t).1)
  r1 s_max A0 f0 F_origin (fun t t0 => conj (@F0 t t0) (@primitive t t0)) _ prefix_bound output_embedded intervals).
by exists A.
Qed.

End WeightedHardyInequality.
