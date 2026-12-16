(** Zygmund (1959), volume I, Chapter I, (9.16).
    Assemble the weighted inequality for the actual primitive, using
    the prefix bound to remove the lower-end remainder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import RealPower RealPowerContinuity ConjugateExponents RealNormUP NormMetric
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasurableFunctionUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarCutoff DisjointScalarCutoffSeries LebesgueScalarMeasure.
From Zygmund1959 Require Import WeightedHardyPower WeightedHardyOrigin WeightedHardyLocalHolder
  WeightedHardyExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyActualPrimitive.
Variables (R : realType) (r s A : R) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation b n := (n.+2%:R:R).
Local Notation a n := ((b n)^-1).
Local Notation C n := (`[a n,b n]%classic : set R).
Local Notation I x := (`]0,x]%classic : set R).
Local Notation Z x := (`[0,x]%classic : set R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation U t := (real_power t s*real_power (f t) r).
Local Notation D t := (real_power t (s-r)*real_power (F t) r).
Local Notation h t := (real_power (U t) r^-1).
Local Notation k t := (real_power (D t) q^-1).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M n g := (@is_measure_measurable_function R R [the topologicalType of scalar]
  (measure_restrict L (C n)) (total_scalar_function g)).
Local Notation integral J g w := (is_measure_subset_integral L J (real_total_integrand g) w%:E).

Theorem zygmund_I_9_16_actual_primitive_bound (u d : nat -> R) (u_prefix : R -> R) :
  1 < r -> s < r-1 -> 0 <= A -> (forall t, 0 <= f t) -> F 0 = 0 ->
  (forall t, 0 < t -> 0 <= F t /\ integral (I t) f (F t)) ->
  is_measure_summable L (real_total_integrand (total_scalar_cutoff P (fun t => U t))) ->
  (forall t, 0 < t -> 0 <= u_prefix t /\
    integral (Z t) (total_scalar_cutoff P (fun x => U x)) (u_prefix t) /\
    `|F t| <= real_power (u_prefix t) r^-1*real_power (p^-1*real_power t p) q^-1) ->
  is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff P (fun t => D t))) ->
  (forall n, 0 <= u n <= A /\ 0 <= d n /\
    integral (C n) (fun t => U t) (u n) /\ integral (C n) (fun t => D t) (d n) /\
    M n (fun t => h t) /\ M n (fun t => k t)) ->
  exists v : R, integral P (fun t => D t) v /\ 0 <= v /\ v <= real_power (r/(r-1-s)) r*A.
Proof.
move=> r1 s_max A0 f0 F_at_origin prefix weighted_energy prefix_bounds measured intervals.
have r0 := lt_trans ltr01 r1.
have denom0 : 0 < r-1-s by rewrite subr_gt0.
have a0 n : 0 < a n by rewrite invr_gt0 ltr0n.
have ab n : a n < b n.
  have one_b : 1 < b n by change (is_true ((1%:R:R) < b n)); rewrite ltr_nat.
  have above := lt_trans ltr01 one_b.
  have inv_bound : a n < (1:R)^-1 by rewrite (@ltf_pV2 R _ _ above ltr01).
  have below : a n < 1 by rewrite invr1 in inv_bound.
  exact: lt_trans below one_b.
have ratio : p*q^-1 = (r-1-s)/r.
  rewrite /finite_conjugate_exponent; field; by rewrite ?gt_eqF ?subr_gt0.
pose E n := real_power (a n) (s-r+1)*real_power (F (a n)) r/(r-1-s).
have E0 n : 0 <= E n by apply: divr_ge0 (ltW denom0); exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have F0 t : 0 < t -> 0 <= F t by move=> pos; exact: (prefix t pos).1.
have small_E eps : 0 < eps -> exists N, forall n, (N <= n)%N -> E n < eps.
  move=> eps0.
  pose target := eps*(r-1-s)/2.
  have target0 : 0 < target by rewrite /target divr_gt0 ?mulr_gt0 ?ltr0n.
  pose bound := real_power target r^-1.
  have bound0 : 0 < bound := real_power_strictly_positive _ target0.
  have [delta [delta0 near]] := @zygmund_I_9_16_normalised_prefix_at_origin R r s
    (total_scalar_cutoff P (fun t => U t)) F u_prefix r1 s_max weighted_energy
    (fun t => nonnegative_scalar_cutoff P (fun _ => mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)) t)
    prefix_bounds bound bound0.
  have [N small] := @zygmund_I_9_16_exhaustion_left_small R delta delta0.
  exists N=> n Nn.
  have F_nonnegative := F0 (a n) (a0 n).
  have below := near (a n) (andb_true_intro (conj (a0 n) (ltW (small n Nn)))).
  rewrite (ger0_norm F_nonnegative) ratio in below.
  have product0 : 0 <= F (a n)*real_power (a n) (-((r-1-s)/r)) :=
    mulr_ge0 F_nonnegative (real_power_nonnegative _ _).
  have power := @real_power_monotone R _ _ r product0 below r0.
  have root : real_power bound r = target := @real_power_inverse_power R target r (ltW target0) r0.
  rewrite root in power.
  rewrite /E (@zygmund_I_9_16_boundary_power R r s (a n) (F (a n)) r1 (a0 n) F_nonnegative).
  rewrite ltr_pdivrMr //.
  apply: le_lt_trans power _.
  by rewrite /target ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?mulr_gt0 ?ltr1n.
apply: (@zygmund_I_9_16_exhaust_weighted_integral R r s A F d E r1 s_max A0
  (fun n => (intervals n).2.1) E0 small_E measured (fun n => (intervals n).2.2.2.1)).
move=> n.
have [/andP[u0 u_A] [d0 [int_u [int_d [meas_h meas_k]]]]] := intervals n.
have local := @zygmund_I_9_16_finite_holder_estimate R r s (a n) (b n) f F (u n) (d n)
  r1 s_max (a0 n) (ab n) u0 d0 f0 F_at_origin
  (fun t at_t => F0 t (lt_le_trans (a0 n) (andP (ltac:(by move: at_t; rewrite set_itvcc) : a n <= t <= b n)).1))
  (fun t t0 _ => (prefix t t0).2) meas_h meas_k int_u int_d.
apply: le_trans local _; rewrite lerD2l.
rewrite -[leLHS]mulrA -[leRHS]mulrA.
apply: (@ler_wpM2l R (r/(r-1-s)) (ltW (divr_gt0 r0 denom0))).
apply: (@ler_wpM2r R (real_power (d n) ((r-1)/r)) (real_power_nonnegative _ _)).
have inverse_r0 : 0 < r^-1 by rewrite invr_gt0.
exact (@real_power_monotone R (u n) A r^-1 u0 u_A inverse_r0).
Qed.

End WeightedHardyActualPrimitive.
