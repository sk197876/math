(** Zygmund (1959), volume I, Chapter I, (9.16).
    Apply weighted Hölder to the second derivative term on a truncated
    interval and use its actual finite integration-by-parts identity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring lra.
From Federer Require Import RealPower RealPowerContinuity ConjugateExponents LpConjugatePair RealNormUP NormMetric
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureRestrictionSupport RestrictedAlmostEverywhere
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasurableFunctionUP TotalScalarLpUP TotalLpPairingBound SummableRealFunctionUP SummableRealArithmetic
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From GT2001 Require Import PotentialLpHolder.
From Zygmund1959 Require Import WeightedHardyPower WeightedHardyIntegrationByParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyLocalHolder.
Variables (R : realType) (r s a b : R) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation C := (`[a,b]%classic : set R).
Local Notation I t := (`]0,t]%classic : set R).
Local Notation mu := (measure_restrict L C).
Local Notation measure_mu := (measure_restrict_is_measure LM C).
Local Notation q := (finite_conjugate_exponent r).
Local Notation A t := (real_power t s*real_power (f t) r).
Local Notation D t := (real_power t (s-r)*real_power (F t) r).
Local Notation P t := (real_power t (s-r+1)*real_power (F t) r).
Local Notation T t := (real_power t (s-r+1)*real_power (F t) (r-1)*f t).
Local Notation h t := (real_power (A t) r^-1).
Local Notation k t := (real_power (D t) q^-1).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M g := (@is_measure_measurable_function R R [the topologicalType of scalar] mu (total_scalar_function g)).
Local Notation integral A g v := (is_measure_subset_integral L A (real_total_integrand g) v%:E).

Theorem zygmund_I_9_16_finite_holder_estimate (aI dI : R) :
  1 < r -> s < r-1 -> 0 < a -> a < b -> 0 <= aI -> 0 <= dI ->
  (forall t, 0 <= f t) -> F 0=0 -> (forall t, C t -> 0 <= F t) ->
  (forall t, 0 < t -> t <= b -> integral (I t) f (F t)) ->
  M (fun t => h t) -> M (fun t => k t) ->
  integral C (fun t => A t) aI -> integral C (fun t => D t) dI ->
  dI <= P a/(r-1-s)+(r/(r-1-s))*real_power aI r^-1*real_power dI ((r-1)/r).
Proof.
move=> r1 s_max a0 ab aI0 dI0 f0 F_origin F0 prefix meas_h meas_k int_A int_D.
have r0 := lt_trans ltr01 r1.
have q1 := finite_conjugate_exponent_strict r1.
have q0 := lt_trans ltr01 q1.
have measured := lebesgue_scalar_segment_measurable a b.
have convert g u : integral C g u -> is_measure_integral mu (real_total_integrand g) u%:E.
  exact: (@restricted_integral_zero_extension_iff R R L LM C _ _ measured).2.
have equal_on (g h : R -> R) v :
    (forall t, C t -> g t=h t) -> is_measure_integral mu (real_total_integrand g) v%:E ->
    is_measure_integral mu (real_total_integrand h) v%:E.
  move=> same original; apply: (@measure_integral_almost_equal R R mu measure_mu _ _ _ original).
  apply/(@restricted_almost_everywhere_iff R R L C _).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _ Ct.
  exists (h t)%:E; by rewrite !real_total_integrand_graph same.
have power_h t : C t -> A t=real_power `|h t| r.
  move=> _; rewrite (ger0_norm (real_power_nonnegative _ _)) real_power_inverse_power //.
  exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have power_k t : C t -> D t=real_power `|k t| q.
  move=> _; rewrite (ger0_norm (real_power_nonnegative _ _)) real_power_inverse_power //.
  exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have [Lp_h norm_h] := @gt_scalar_lp_of_power R R mu measure_mu r (fun t => h t) aI (ltW r1) aI0 meas_h
  (equal_on _ _ _ power_h (convert _ _ int_A)).
have [Lp_k norm_k] := @gt_scalar_lp_of_power R R mu measure_mu q (fun t => k t) dI (ltW q1) dI0 meas_k
  (equal_on _ _ _ power_k (convert _ _ int_D)).
have pair : is_lp_conjugate_pair r%:E q%:E by left; exists r.
have [c [int_hk holder]] := @total_lp_pairing_integral_bound R R mu measure_mu r%:E q%:E
  (fun t => h t) (fun t => k t) pair Lp_h Lp_k.
have inverse_q : q^-1=(r-1)/r by rewrite /finite_conjugate_exponent invfM invrK mulrC.
have factors t : C t -> h t*k t=T t.
  move=> Ct; have a_t : a <= t by move: Ct; rewrite set_itvcc=> /andP[].
  rewrite inverse_q.
  exact: (@zygmund_I_9_16_holder_factors R r s t (F t) (f t) r1 (lt_le_trans a0 a_t) (F0 t Ct) (f0 t)).
have int_T := equal_on _ _ c factors int_hk.
have scaled_D := @real_total_integral_scale R R mu measure_mu _ dI (s-r+1) (convert _ _ int_D).
have scaled_T := @real_total_integral_scale R R mu measure_mu _ c r int_T.
have sum := @real_total_integral_add R R mu measure_mu _ _ _ _ scaled_D scaled_T.
have printed := @zygmund_I_9_16_finite_integration_by_parts R r s f F a b r1 s_max a0 ab f0 F_origin prefix.
have rep t : C t -> (s-r+1)*D t+r*T t=(s-r+1)*real_power t (s-r)*real_power (F t) r+
  r*real_power t (s-r+1)*real_power (F t) (r-1)*f t by move=> _; rewrite !mulrA.
have equal := EFin_inj (measure_integral_unique (equal_on _ _ _ rep sum) (convert _ _ printed)).
have c_bound : c <= real_power aI r^-1*real_power dI ((r-1)/r).
  apply: le_trans (ler_norm c) _.
  by rewrite norm_h norm_k inverse_q in holder.
have denominator0 : 0 < r-1-s by rewrite subr_gt0.
have P0 : 0 <= P b := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have local : dI <= P a/(r-1-s)+(r/(r-1-s))*c.
  rewrite [r/(r-1-s)*c]mulrAC -mulrDl ler_pdivlMr //; nra.
apply: le_trans local _; rewrite lerD2l -[leRHS]mulrA.
exact: (@ler_wpM2l R (r/(r-1-s)) (ltW (divr_gt0 r0 denominator0)) _ _ c_bound).
Qed.

End WeightedHardyLocalHolder.
