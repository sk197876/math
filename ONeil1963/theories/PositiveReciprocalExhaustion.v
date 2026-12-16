(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Pass the reciprocal substitution on finite positive intervals
    to the positive half-line by monotone convergence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import ExtendedRealOrderTopology ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral MeasurableFunctionUP MeasurableZeroExtension
  MeasurableGraphEquivalence MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension
  SummableRealFunctionUP TotalScalarCutoff DisjointScalarCutoffSeries RealTotalCharacteristicBounds
  RealNonnegativeIntegralValueLimit LebesgueScalarMeasure EuclideanLebesgueBoxes StieltjesSegmentIdentity.
From ONeil1963 Require Import PositiveReciprocalSubstitution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositiveReciprocalExhaustion.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation b n := (n.+2%:R:R).
Local Notation a n := ((b n)^-1).
Local Notation I n := (`]a n,b n[%classic : set R).
Local Notation integrand C h := (real_total_integrand (total_scalar_cutoff C h)).

Lemma oneil_positive_reciprocal_exhaustion_value (f : R -> R) v :
  (forall t, P t -> 0 <= f t) -> is_measure_integral L (integrand P f) v ->
  exists u : nat -> \bar R,
    (forall n, is_measure_subset_integral L (I n) (real_total_integrand f) (u n)) /\
    extended_order_limit u v.
Proof.
move=> f0 integral.
have b0 n : 0 < b n by rewrite ltr0n.
have a0 n : 0 < a n by rewrite invr_gt0.
have inside n : I n `<=` P.
  move=> t; rewrite set_itvoo=> /andP[above _]; exact: lt_trans (a0 n) above.
have ordered n m : (n <= m)%N -> I n `<=` I m.
  move=> nm t; rewrite !set_itvoo=> /andP[lower upper].
  have compare : b n <= b m by rewrite ler_nat.
  have inverse : a m <= a n by rewrite (@lef_pV2 R _ _ (b0 m) (b0 n)).
  by apply/andP; split; [exact: le_lt_trans inverse lower|exact: lt_le_trans upper compare].
have nonnegative S : S `<=` P -> forall t, 0 <= total_scalar_cutoff S f t.
  move=> sub t; case: (pselect (S t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t); exact: f0 t (sub t at_t).
  by rewrite (total_scalar_cutoff_off _ at_t).
have measured n : is_measure_measurable_function L (integrand (I n) f).
  have on_I := @measurable_zero_extension R R (extended_real_line R) L LM 0%E (I n) _
    (lebesgue_scalar_open_interval_measurable _ _) integral.1.
  apply: (measurable_function_graph_equivalent _ on_I)=> t z.
  case: (pselect (I n t))=> at_t.
  - by rewrite partial_function_zero_extension_on // !real_total_integrand_graph
      (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (inside n t at_t)).
  rewrite partial_function_zero_extension_off // real_total_integrand_graph (total_scalar_cutoff_off _ at_t).
  by split=> eq; exact: esym eq.
pose u n := measure_lower_integral L (integrand (I n) f).
have local n : is_measure_integral L (integrand (I n) f) (u n).
  exact: (@nonnegative_measurable_function_integral R R L LM _ (measured n)
    (@real_total_nonnegative_almost R R L LM _ (nonnegative (I n) (inside n)))).1.
have steps n t : total_scalar_cutoff (I n) f t <= total_scalar_cutoff (I n.+1) f t.
  case: (pselect (I n t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ (ordered n n.+1 (leqnSn n) t at_t)).
  rewrite (total_scalar_cutoff_off _ at_t).
  exact (nonnegative (I n.+1) (inside n.+1) t).
have converges t : extended_order_limit (fun n => (total_scalar_cutoff (I n) f t)%:E) (total_scalar_cutoff P f t)%:E.
  case: (pselect (P t))=> t0.
  - have inv0 : 0 < t^-1 by rewrite invr_gt0.
    pose N := maxn (Num.bound t) (Num.bound (t^-1)).
    apply: (@eventually_constant_order_limit R _ _ N)=> n Nn.
    have large : t < b n.
      apply: lt_le_trans (archi_boundP (ltW t0)) _.
      by rewrite ler_nat; exact: leqW (leqW (leq_trans (leq_maxl _ _) Nn)).
    have large_inv : t^-1 < b n.
      apply: lt_le_trans (archi_boundP (ltW inv0)) _.
      by rewrite ler_nat; exact: leqW (leqW (leq_trans (leq_maxr _ _) Nn)).
    have small : a n < t by rewrite -[t in (_ < t)]invrK (@ltf_pV2 R _ _ (b0 n) inv0).
    have at_t : I n t by rewrite set_itvoo; apply/andP; split.
    by rewrite (total_scalar_cutoff_on _ at_t) (total_scalar_cutoff_on _ t0).
  apply: (@eventually_constant_order_limit R _ _ 0%N)=> n _.
  by rewrite (total_scalar_cutoff_off _ t0)
    (total_scalar_cutoff_off _ (fun h => t0 (inside n t h))).
exists u; split.
  move=> n; apply: (measure_integral_graph_equivalent _ (local n))=> t z.
  exact: iff_sym (@total_scalar_cutoff_integrand_graph R R (I n) f t z).
exact: (@real_nonnegative_integral_value_limit R R L LM (fun n => total_scalar_cutoff (I n) f)
  (total_scalar_cutoff P f) u v (fun n => nonnegative (I n) (inside n)) steps converges local integral).
Qed.

Theorem oneil_2_6_positive_reciprocal_substitution (g : R -> R) v :
  (forall t, P t -> 0 <= g t) ->
  is_measure_measurable_function L (integrand P g) ->
  is_measure_measurable_function L (integrand P (fun t => g t^-1*(t^-1)^+2)) ->
  (is_measure_integral L (integrand P g) v <->
   is_measure_integral L (integrand P (fun t => g t^-1*(t^-1)^+2)) v).
Proof.
move=> g0 measured measured_inverse.
pose inverse t := g t^-1*(t^-1)^+2.
have inverse0 t : P t -> 0 <= inverse t.
  move=> inside; apply: mulr_ge0 (sqr_ge0 _).
  apply: g0; by change (is_true (0 < t^-1)); rewrite invr_gt0.
have integral_exists h : (forall t, P t -> 0 <= h t) -> is_measure_measurable_function L (integrand P h) ->
    exists w, is_measure_integral L (integrand P h) w.
  move=> h0 meas_h.
  have nonneg t : 0 <= total_scalar_cutoff P h t.
    case: (pselect (P t))=> at_t.
    - by rewrite (total_scalar_cutoff_on _ at_t); exact: h0.
    by rewrite (total_scalar_cutoff_off _ at_t).
  eexists; exact: (@nonnegative_measurable_function_integral R R L LM _ meas_h
    (@real_total_nonnegative_almost R R L LM _ nonneg)).1.
have equality w w' : is_measure_integral L (integrand P g) w ->
    is_measure_integral L (integrand P inverse) w' -> w = w'.
  move=> integral_g integral_inverse.
  have [u [int_u limit_u]] := oneil_positive_reciprocal_exhaustion_value g0 integral_g.
  have [u' [int_u' limit_u']] := oneil_positive_reciprocal_exhaustion_value inverse0 integral_inverse.
  have same n : u n = u' n.
    have low0 : 0 < a n by rewrite invr_gt0 ltr0n.
    have one_b : 1 < b n by change (is_true ((1%:R:R) < b n)); rewrite ltr_nat.
    have inv_lt : a n < (1:R)^-1 by rewrite (@ltf_pV2 R _ _ (lt_trans ltr01 one_b) ltr01).
    have low_high : a n < b n by rewrite invr1 in inv_lt; exact: lt_trans inv_lt one_b.
    have exchanged := (@oneil_2_6_positive_reciprocal_substitution_interval R (a n) (b n)
      g (u' n) low0 low_high).1 (int_u' n).
    by rewrite invrK in exchanged; exact: measure_integral_unique (int_u n) exchanged.
  have functions_equal : u = u' := funext same.
  by rewrite functions_equal in limit_u; exact: extended_order_limit_unique limit_u limit_u'.
split=> integral.
- have [w valid] := integral_exists _ inverse0 measured_inverse.
  by rewrite (equality _ _ integral valid).
have [w valid] := integral_exists _ g0 measured.
by rewrite -(equality _ _ valid integral).
Qed.

End PositiveReciprocalExhaustion.
