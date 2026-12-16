(** Zygmund (1959), volume I, Chapter I, (9.16).
    The weighted Hölder bound and absolute continuity of the
    weighted energy integral give the vanishing boundary
    product at the lower end of the integration interval. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring.
From Federer Require Import RealPower RealPowerDivision RealPowerPositiveBaseIterate RealPowerSuccessor
  ConjugateExponents MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralAbsoluteContinuity MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialZeroExtension PartialAbsolutePartsGraph
  LebesgueScalarMeasure EuclideanLebesgueBoxes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyOrigin.
Variables (R : realType) (r s : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation alpha := (p*q^-1).
Local Notation K := (real_power p^-1 q^-1).
Local Notation I x := (`[(0:R),x]%classic : set R).

Theorem zygmund_I_9_16_normalise_prefix (x a F : R) :
  1 < r -> s < r-1 -> 0 < x -> 0 <= a ->
  `|F| <= real_power a r^-1*real_power (p^-1*real_power x p) q^-1 ->
  `|F|*real_power x (-alpha) <= K*real_power a r^-1.
Proof.
move=> r1 s_max x0 a0 upper.
have denom : 0 < r-1 by rewrite subr_gt0.
have p0 : 0 < p by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have factor := real_power_nonnegative x (-alpha).
have estimate := @ler_wpM2r R _ factor _ _ upper.
rewrite (@real_power_product R p^-1 (real_power x p) q^-1 (ltW (ltac:(by rewrite invr_gt0) : 0 < p^-1))
  (real_power_nonnegative _ _)) real_power_positive_base_iterate // in estimate.
have regroup : real_power a r^-1*(K*real_power x alpha)*real_power x (-alpha)=
    K*real_power a r^-1*(real_power x alpha*real_power x (-alpha)) by ring.
by rewrite regroup -real_power_add_exponents_positive // addrN real_power_zero_exponent mulr1 in estimate.
Qed.

Theorem zygmund_I_9_16_normalised_prefix_at_origin (g F a : R -> R) :
  1 < r -> s < r-1 -> is_measure_summable Leb (real_total_integrand g) -> (forall t, 0 <= g t) ->
  (forall x, 0 < x -> 0 <= a x /\
    is_measure_subset_integral Leb (I x) (real_total_integrand g) (a x)%:E /\
    `|F x| <= real_power (a x) r^-1*real_power (p^-1*real_power x p) q^-1) ->
  forall e, 0 < e -> exists delta, 0 < delta /\ forall x, 0 < x <= delta -> `|F x|*real_power x (-alpha) <= e.
Proof.
move=> r1 s_max summable positive prefixes e e0.
have r0 := lt_trans ltr01 r1.
have invr0 : 0 < r^-1 by rewrite invr_gt0.
have K0 := real_power_nonnegative p^-1 q^-1.
have one_le : 1 <= K+1 by rewrite addrC lerDl.
have K1 : 0 < K+1 := lt_le_trans ltr01 one_le.
pose b := e/(K+1).
have b0 : 0 < b := divr_gt0 e0 K1.
pose tolerance := real_power b r.
have tolerance0 := real_power_strictly_positive r b0.
have [delta [delta0 small]] := @measure_integral_absolute_continuity R R Leb measure_Leb
  (real_total_integrand g) tolerance summable tolerance0.
exists delta; split=> // x /andP[x0 x_small].
have [a0 [int_x prefix]] := prefixes x x0.
have size : (Leb (I x) <= delta%:E)%E.
  by rewrite (@lebesgue_scalar_segment R 0 x (ltW x0)) subr0 lee_fin.
have [v [int_abs v_small]] := small (I x) (lebesgue_scalar_segment_measurable 0 x) size.
have int_g_abs : is_measure_subset_integral Leb (I x)
    (partial_extended_function_absolute_value (real_total_integrand g)) (a x)%:E.
  apply: (measure_integral_graph_equivalent _ int_x)=> t z.
  case: (pselect (I x t))=> inside.
  - rewrite !(partial_function_zero_extension_on _ _ _ inside).
    split.
    + move/real_total_integrand_graph=> <-; exists (g t)%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin (ger0_norm (positive t)).
    move=> [a' [ha <-]]; rewrite -((real_total_integrand_graph g t a').1 ha) abse_EFin (ger0_norm (positive t)).
    by apply/real_total_integrand_graph.
  by rewrite !(partial_function_zero_extension_off _ _ _ inside).
have eq := EFin_inj (measure_integral_unique int_abs int_g_abs).
rewrite eq in v_small.
have root : real_power (a x) r^-1 <= b.
  have bound := @real_power_monotone R _ _ r^-1 a0 (ltW v_small) invr0.
  by rewrite (@real_power_root_cancel R b r (ltW b0) r0) in bound.
apply: le_trans (@zygmund_I_9_16_normalise_prefix x (a x) (F x) r1 s_max x0 a0 prefix) _.
apply: le_trans (@ler_wpM2l R K K0 _ _ root) _.
rewrite /b mulrA ler_pdivrMr //.
rewrite mulrDr mulr1 [e*K]mulrC lerDl.
exact: ltW e0.
Qed.

End WeightedHardyOrigin.
