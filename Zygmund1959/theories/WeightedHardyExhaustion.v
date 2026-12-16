(** Zygmund (1959), volume I, Chapter I, (9.16).
    Exhaust the positive half-line by compact intervals and pass from
    the finite weighted inequalities to the full output integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealPower ExtendedRealOrderTopology ExtendedRealOrderLimit
  LebesgueScalarMeasure MeasureUP MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureNonnegativeIntegral MeasureIntegralComparison PartialExtendedOrderLoci RealNonnegativeIntegralValueLimit RealTotalCharacteristicBounds
  MeasurableFunctionUP SummableRealFunctionUP MeasureIntegralGraphEquivalence TotalScalarCutoff
  StieltjesSegmentIdentity.
From Zygmund1959 Require Import WeightedHardyLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyExhaustion.
Variables (R : realType) (r s A : R) (F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation u n := (n.+2%:R:R).
Local Notation C n := (`[(u n)^-1,u n]%classic : set R).
Local Notation energy := (fun t => real_power t (s-r)*real_power (F t) r).
Local Notation d_cut n := (total_scalar_cutoff (C n) energy).
Local Notation d_full := (total_scalar_cutoff P energy).

Lemma zygmund_I_9_16_exhaustion_left_small (e : R) :
  0 < e -> exists N, forall n, (N <= n)%N -> (u n)^-1 < e.
Proof.
move=> e0; exists (Num.bound (e^-1))=> n Nn.
have inv_e0 : 0 < e^-1 by rewrite invr_gt0.
have inv_lt : e^-1 < u n.
  apply: lt_le_trans (archi_boundP (ltW inv_e0)) _.
  by rewrite ler_nat; exact: leqW (leqW Nn).
by rewrite -[e in (_ < e)]invrK ltf_pV2 ?posrE ?ltr0n.
Qed.

Theorem zygmund_I_9_16_exhaust_weighted_integral (d e : nat -> R) :
  1 < r -> s < r-1 -> 0 <= A ->
  (forall n, 0 <= d n) -> (forall n, 0 <= e n) ->
  (forall eps, 0 < eps -> exists N, forall n, (N <= n)%N -> e n < eps) ->
  is_measure_measurable_function L (real_total_integrand d_full) ->
  (forall n, is_measure_subset_integral L (C n) (real_total_integrand energy) (d n)%:E) ->
  (forall n, d n <= e n+(r/(r-1-s))*real_power A r^-1*real_power (d n) ((r-1)/r)) ->
  exists v : R, is_measure_subset_integral L P (real_total_integrand energy) v%:E /\
    0 <= v /\ v <= real_power (r/(r-1-s)) r*A.
Proof.
move=> r1 s_max A0 d0 e0 small measured local_integral estimate.
have energy0 t : 0 <= energy t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have positive n t : C n t -> P t.
  rewrite set_itvcc=> /andP[on_left _].
  have inv0 : 0 < (u n)^-1 by rewrite invr_gt0 ltr0n.
  exact: lt_le_trans inv0 on_left.
have cut_nonnegative S t : 0 <= total_scalar_cutoff S energy t.
  case: (pselect (S t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t); exact: energy0.
  by rewrite (total_scalar_cutoff_off _ at_t).
have nested n m : (n <= m)%N -> C n `<=` C m.
  move=> nm t; rewrite !set_itvcc=> /andP[lower upper].
  have um : u n <= u m by rewrite ler_nat.
  have un0 : 0 < u n by rewrite ltr0n.
  have um0 : 0 < u m by rewrite ltr0n.
  have inv : (u m)^-1 <= (u n)^-1 by rewrite (@lef_pV2 R _ _ um0 un0).
  apply/andP; split; [exact: le_trans inv lower|exact: le_trans upper um].
have order n t : d_cut n t <= d_cut n.+1 t.
  case: (pselect (C n t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (nested n n.+1 (leqnSn n) t at_t)).
  by rewrite (total_scalar_cutoff_off _ at_t); exact: cut_nonnegative.
have point_limit t : extended_order_limit (fun n => (d_cut n t)%:E) (d_full t)%:E.
  case: (pselect (P t))=> t0.
    have [N small_left] := zygmund_I_9_16_exhaustion_left_small t0.
    pose K := maxn N (Num.bound t).
    apply: (@eventually_constant_order_limit R _ _ K)=> n Kn.
    have Nn := leq_trans (leq_maxl N (Num.bound t)) Kn.
    have tn := leq_trans (leq_maxr N (Num.bound t)) Kn.
    have upper : t <= u n.
      apply: le_trans (ltW (archi_boundP (ltW t0))) _.
      by rewrite ler_nat; exact: leqW (leqW tn).
    have at_t : C n t by rewrite set_itvcc; apply/andP; split; first exact: ltW (small_left n Nn).
    by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ t0).
  apply: (@eventually_constant_order_limit R _ _ 0%N)=> n _.
  by rewrite (total_scalar_cutoff_off _ (fun h => t0 (positive n t h))) (total_scalar_cutoff_off _ t0).
have [whole _] := @nonnegative_measurable_function_integral R R L LM _ measured
  (@real_total_nonnegative_almost R R L LM _ (cut_nonnegative P)).
have truncated n : is_measure_integral L (real_total_integrand (d_cut n)) (d n)%:E.
  apply: (measure_integral_graph_equivalent _ (local_integral n))=> t v.
  exact: total_scalar_cutoff_integrand_graph.
have converges := @real_nonnegative_integral_value_limit R R L LM (fun n => d_cut n) d_full
  (fun n => (d n)%:E) _ (fun n => cut_nonnegative (C n)) order point_limit truncated whole.
have increases : extended_increases_to (fun n => (d n)%:E) (measure_lower_integral L (real_total_integrand d_full)).
  split; last exact converges.
  move=> n m nm; apply: (@measure_integral_monotone R R L LM _ _ _ _ (truncated n) (truncated m)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (d_cut n t)%:E,(d_cut m t)%:E; rewrite !real_total_integrand_graph lee_fin.
  split=> //; split=> //.
  case: (pselect (C n t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (nested n m nm t at_t)).
  by rewrite (total_scalar_cutoff_off _ at_t); exact: cut_nonnegative.
have [v [value [v0 bound]]] := @zygmund_I_9_16_limit_of_truncated_holder R r s A d e _
  r1 s_max A0 d0 e0 increases small estimate.
rewrite value in whole.
exists v; split=> //; apply: (measure_integral_graph_equivalent _ whole)=> t z.
exact: iff_sym (@total_scalar_cutoff_integrand_graph R R P energy t z).
Qed.

End WeightedHardyExhaustion.
