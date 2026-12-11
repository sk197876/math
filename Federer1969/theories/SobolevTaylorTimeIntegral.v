(** Federer (1969), 5.2.4, p. 538, the time measure and the finite
    moment of the temporal majorant. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import RealMetricBackground RealPower
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureBasic MeasureSplit MeasureFiniteClosure MeasureIntegralGraphEquivalence
  RestrictedIntegralIdentity SubsetIntegralNullReplacement
  SummableRealFunctionUP SummableRealArithmetic LebesgueScalarMeasure
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic
  LebesgueCharacteristicQuotients
  SobolevTaylorWeight SobolevTaylorSegment NormedStieltjesUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_taylor_time_domain]: the point t=1 may
    be left out of the Lebesgue parameter integral on [0,1] in
    Federer 5.2.4, p. 538. The affine change of variables uses
    the positive factor (1-t) on this set. *)
Definition sobolev_taylor_time_domain (R : realType) : set (real_line_metric R) :=
  [set t : real_line_metric R | 0 <= t < 1].

(** Source for [sobolev_taylor_time_domain_measurable]: measurability
    of the interval in the remainder calculation of Federer 5.2.4,
    p. 538, before application of the scalar integral formula. *)
Lemma sobolev_taylor_time_domain_measurable (R : realType) :
  measure_measurable (@lebesgue_scalar_measure R) (@sobolev_taylor_time_domain R).
Proof.
have hEq : @sobolev_taylor_time_domain R = (`[0,1] : set (real_line_metric R)) `\` [set 1].
  apply/seteqP; split=>t.
  - rewrite /sobolev_taylor_time_domain /= => /andP [ht0 ht1].
    split.
    + by rewrite /= in_itv /= ht0 (ltW ht1).
    + move=> h; by rewrite h ltxx in ht1.
  - move=> [ht hn].
    move: ht; rewrite /= in_itv /= => /andP [ht0 ht1].
    rewrite /sobolev_taylor_time_domain /= ht0 /=.
    have hNe : t != 1 by apply/eqP=>he; exact: hn he.
    by rewrite lt_neqAle hNe ht1.
rewrite hEq; apply: (measure_measurable_difference (lebesgue_scalar_is_measure R)).
- exact: lebesgue_closed_test_interval_measurable.
- apply: (measure_null_measurable (lebesgue_scalar_is_measure R)).
  exact: lebesgue_scalar_singleton.
Qed.

(** Source for [sobolev_taylor_continuous_time_integral]: the Stieltjes
    value of the continuous Taylor majorant is also its real integral
    over the chosen parameter measure, by removing the single endpoint
    after the existing segment identity. Federer 5.2.4, p. 538. *)
Lemma sobolev_taylor_continuous_time_integral (R : realType)
    (g : real_line_metric R -> real_line_metric R) :
  continuous g ->
  let nu := measure_restrict (@lebesgue_scalar_measure R) (@sobolev_taylor_time_domain R) in
  exists c, has_normed_stieltjes_integral (fun t : R^o => `|t|) g id 0 1 c /\
    is_measure_integral nu (real_total_integrand g) c%:E.
Proof.
move=> hg nu.
have [c [hc hClosed]] := sobolev_continuous_segment_scalar_integral hg.
have hm := lebesgue_scalar_is_measure R.
have hB := @lebesgue_closed_test_interval_measurable R 0 1.
have hOld := (restricted_integral_zero_extension_iff hm (real_total_integrand g) c%:E hB).1 hClosed.
have hNew : is_measure_subset_integral (@lebesgue_scalar_measure R)
    (@sobolev_taylor_time_domain R) (real_total_integrand g) c%:E.
  apply: (@subset_integral_null_replacement R R _ _ (`[0,1] : set (real_line_metric R))
    _ [set 1] _ hm (lebesgue_scalar_singleton (1 : R)) _ hOld).
  move=>t hn; rewrite /sobolev_taylor_time_domain /= in_itv /=.
  have hNe : t != 1 by apply/eqP=>he; exact: hn he.
  by rewrite [t < 1]lt_neqAle hNe.
have hRestriction := @restricted_integral_zero_extension_iff R R
  (@lebesgue_scalar_measure R) hm (@sobolev_taylor_time_domain R)
  (real_total_integrand g) c%:E (@sobolev_taylor_time_domain_measurable R).
exists c; split; first exact hc.
exact (hRestriction.2 hNew).
Qed.

(** Source for [sobolev_taylor_scaled_time_integral]: the last integral
    in the remainder computation of Federer 5.2.4, p. 538.
    A real constant times (1-t)^(p-1) has integral that constant
    divided by p, including when the constant is zero. *)
Lemma sobolev_taylor_scaled_time_integral (R : realType) (p C : R) :
  0 < p ->
  let nu := measure_restrict (@lebesgue_scalar_measure R) (@sobolev_taylor_time_domain R) in
  is_measure_integral nu
    (real_total_integrand (fun t => C * real_power (1-t) (p-1))) (C/p)%:E.
Proof.
move=> hp nu.
have hm := lebesgue_scalar_is_measure R.
have hi := sobolev_taylor_weight_integral hp.
have hRestriction := @restricted_integral_zero_extension_iff R R
  (@lebesgue_scalar_measure R) hm (@sobolev_taylor_time_domain R)
  (real_total_integrand (fun t => real_power (1-t) (p-1))) (p^-1)%:E
  (@sobolev_taylor_time_domain_measurable R).
have hi' := hRestriction.2 hi.
exact: (@real_total_integral_scale R R nu
  (measure_restrict_is_measure hm _) _ _ C hi').
Qed.
