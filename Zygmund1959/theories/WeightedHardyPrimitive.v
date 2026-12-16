(** Zygmund (1959), volume I, Chapter I, (9.16).
    The first application of Hölder's inequality bounds the
    primitive on (0,x]. The second factor is the actual
    integral of the power with exponent -s/(r-1). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import RealPower RealPowerDivision RealPowerPositiveBaseIterate RealPowerSuccessor
  RealNormUP NormMetric ConjugateExponents LpConjugatePair MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  MeasurableFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalLpPairingBound
  LebesgueScalarMeasure EuclideanLebesgueBoxes RealPowerRadialIntegral RestrictedAlmostEverywhere.
From GT2001 Require Import PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyPrimitive.
Variables (R : realType) (r s x : R) (f : R -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation I := (`]0,x]%classic : set R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb I).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation u := (fun t : R => real_power t (s/r)*f t).
Local Notation v := (fun t : R => real_power t (-(s/r))).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M g := (@is_measure_measurable_function R R [the topologicalType of S] mu (total_scalar_function g)).
Local Notation J g a := (is_measure_subset_integral Leb I (real_total_integrand g) a%:E).
Local Notation A := (fun t : R => real_power t s*real_power (f t) r).

Theorem zygmund_I_9_16_primitive_bound (a : R) :
  1 < r -> s < r-1 -> 0 < x -> 0 <= a -> (forall t, I t -> 0 <= f t) ->
  M u -> M v -> J A a ->
  exists F : R, J f F /\
    `|F| <= real_power a r^-1*real_power (p^-1*real_power x p) q^-1.
Proof.
move=> r1 s_max x0 a0 f0 measurable_u measurable_v IA.
have r0 := lt_trans ltr01 r1.
have q1 := finite_conjugate_exponent_strict r1.
have p0 : 0 < p.
  have denom0 : 0 < r-1 by rewrite subr_gt0.
  by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have measured_I : measure_measurable Leb I.
  have equal : I=(`[0,x]%classic `\` [set (0:R)]).
    apply/seteqP; split=> t.
    - rewrite set_itvoc=> /andP[t0 tx]; split.
      + rewrite set_itvcc; apply/andP; split; first exact: ltW t0.
        exact: tx.
      by move=> tz; move: t0; change (t=0) in tz; rewrite tz ltxx.
    move=> [inside nonzero]; move: inside; rewrite set_itvcc=> /andP[t0 tx].
    rewrite set_itvoc; apply/andP; split; last exact: tx.
    by rewrite lt_neqAle eq_sym t0 andbT; apply/eqP.
  rewrite equal.
  exact: (@measure_measurable_difference R R Leb measure_Leb _ _ (lebesgue_scalar_segment_measurable 0 x)
    (@measure_null_measurable R R Leb measure_Leb _ (lebesgue_scalar_singleton 0))).
have positive t : I t -> 0 < t by rewrite set_itvoc=> /andP[].
have transform g b : J g b -> is_measure_integral mu (real_total_integrand g) b%:E.
  exact: (@restricted_integral_zero_extension_iff R R Leb measure_Leb I _ _ measured_I).2.
have equal_on (g h : R -> R) b :
    (forall t, I t -> g t=h t) -> is_measure_integral mu (real_total_integrand g) b%:E ->
    is_measure_integral mu (real_total_integrand h) b%:E.
  move=> same original; apply: (@measure_integral_almost_equal R R mu measure_mu _ _ _ original).
  apply/(@restricted_almost_everywhere_iff R R Leb I _).
  apply: (measure_almost_everywhere_mono measure_Leb _ (measure_almost_everywhere_true measure_Leb)).
  move=> t _ It; exists (h t)%:E; by rewrite !real_total_integrand_graph same.
have u_power t : I t -> A t=real_power `|u t| r.
  move=> It; have t0 := positive t It.
  rewrite (ger0_norm (mulr_ge0 (real_power_nonnegative _ _) (f0 t It))).
  rewrite (@real_power_product R _ _ r (real_power_nonnegative _ _) (f0 t It)).
  by rewrite real_power_positive_base_iterate // divfK ?gt_eqF.
have value_u := equal_on A _ a u_power (transform A a IA).
have v_power t : I t -> real_power t (p-1)=real_power `|v t| q.
  move=> It; have t0 := positive t It.
  rewrite (ger0_norm (real_power_nonnegative _ _)) real_power_positive_base_iterate //.
  have exponent : (p-1)=-(s/r)*q.
    rewrite /finite_conjugate_exponent.
    by field; rewrite ?gt_eqF ?subr_gt0.
  by rewrite exponent.
have value_power : J (fun t : R => real_power t (p-1)) (p^-1*real_power x p).
  apply: (@real_subset_integral_total R R Leb I _ (positive_radius_power p x) _ _ _).2
    (@positive_radius_power_integral R p x p0 x0).
  - by move=> t; rewrite /positive_radius_power set_itvoc=> ->.
  by move=> t; rewrite /positive_radius_power set_itvoc; case: ifP.
have value_v := equal_on _ _ _ v_power (transform _ _ value_power).
have [Lp_u norm_u] := @gt_scalar_lp_of_power R R mu measure_mu r u a (ltW r1) a0 measurable_u value_u.
have [Lp_v norm_v] := @gt_scalar_lp_of_power R R mu measure_mu q v _ (ltW q1)
  (mulr_ge0 (ltW (ltac:(by rewrite invr_gt0) : 0 < p^-1)) (real_power_nonnegative _ _)) measurable_v value_v.
have pair : is_lp_conjugate_pair r%:E q%:E by left; exists r.
have [F [value_F bound_F]] := @total_lp_pairing_integral_bound R R mu measure_mu r%:E q%:E u v pair Lp_u Lp_v.
have product t : I t -> u t*v t=f t.
  move=> It; have t0 := positive t It.
  by rewrite mulrAC -real_power_add_exponents_positive // addrN real_power_zero_exponent mul1r.
exists F; split.
- apply: (@restricted_integral_zero_extension_iff R R Leb measure_Leb I _ _ measured_I).1.
  exact: (equal_on _ _ F product value_F).
by rewrite norm_u norm_v in bound_F.
Qed.

End WeightedHardyPrimitive.
