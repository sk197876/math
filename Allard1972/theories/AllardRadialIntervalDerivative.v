(** Allard (1972), proof of 5.1(1), p. 445.
    Cut the derivative of t f(t) to the interval of
    integration. The bounded measurable representative
    has the same Lebesgue prefix integrals as the derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  CumulativeIntegrationByParts HalfOpenIntervalAgreement RealCurveDerivativeUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral BorelRegularMeasureUP
  MeasurableFunctionUP MeasurableRealArithmetic MeasurableTotalBasic MeasurableZeroExtension
  MeasurableGraphEquivalence PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  BorelFunctionBasic BVCurveMeasurable RealReciprocalBorel SummableRealFunctionUP CompactSupportFunctionUP CompactSupportUniformBound.
From Allard Require Import AllardRadialFactorDerivative AllardRadialFactorPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntervalDerivative.
Variables (R : realType) (k : nat) (r s L M : R).
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables (u rate w : S -> R).
Local Notation I := [set t : S | (r <= t) && (t <= s)].
Local Notation J := [set t : S | (r <= t) && (t < s)].
Local Notation f := (@allard_radial_factor R k u).
Local Notation h := (fun t : S => t*f t).
Local Notation meas v := (@is_measure_measurable_function R S S lambda (partial_function_total v)).

Definition allard_radial_interval_derivative : S -> R :=
  left_half_open_integrand r s (fun t : S => (t*w t)*(rate t-k%:R/t)).

Theorem allard_radial_interval_derivative_laws :
  0 < r -> r < s -> 0 <= L -> 0 <= M ->
  meas rate -> (forall t : S, I t -> `|rate t| <= M) ->
  compactly_supported_continuous_functions w -> (forall t : S, I t -> w t = f t) ->
  (forall x y : S, I x -> I y -> `|h x-h y| <= L * `|x-y|) ->
  measure_almost_everywhere_on lambda I [set t : S | has_real_curve_derivative u t (rate t)] ->
  [ /\ (forall t : S, t < r -> allard_radial_interval_derivative t = 0),
    (exists C, 0 < C /\ forall t : S, `|allard_radial_interval_derivative t| <= C),
    meas allard_radial_interval_derivative &
    forall t : S, r <= t -> t <= s ->
      is_measure_subset_integral lambda `[r,t] (real_total_integrand allard_radial_interval_derivative)
        (h t-h r)%:E ].
Proof.
move=> r0 rs L0 M0 measurable_rate bound_rate compact_w w_value lipschitz_h derivative_u.
have s0 := lt_trans r0 rs.
split.
- by move=> t tr; rewrite /allard_radial_interval_derivative /left_half_open_integrand leNgt tr.
- have [B [B0 bound_w]] := compact_support_uniform_bound compact_w.
  pose C := 1+(s*B)*(M+k%:R/r).
  have k_r_nonnegative : (0 <= k%:R/r :> R) by rewrite divr_ge0 ?ler0n ?ltW.
  have product_nonnegative : 0 <= (s*B)*(M+k%:R/r).
    by rewrite mulr_ge0 ?addr_ge0 ?M0 ?k_r_nonnegative ?mulr_ge0 ?B0 ?ltW.
  have C0 : 0 < C by apply: lt_le_trans ltr01 _; rewrite /C lerDl.
  exists C; split; first exact: C0.
  move=> t; rewrite /allard_radial_interval_derivative /left_half_open_integrand.
  case: ifP=> [/andP [rt ts]|_]; last by rewrite normr0 ltW.
  have it : I t by rewrite /= rt ltW.
  have t0 := lt_le_trans r0 rt.
  have inverse_t_r : t^-1 <= r^-1 by rewrite lef_pV2.
  have qr_t : `|k%:R/t| <= k%:R/r.
    have nonnegative : (0 <= k%:R/t :> R) by rewrite divr_ge0 ?ler0n ?ltW.
    rewrite (ger0_norm nonnegative).
    apply: ler_wpM2l; first exact: ler0n.
    exact: inverse_t_r.
  have rate_diff : `|rate t-k%:R/t| <= M+k%:R/r.
    exact: le_trans (ler_normB _ _) (lerD (bound_rate t it) qr_t).
  rewrite !normrM (gtr0_norm t0).
  have htb := ler_pM (ltW t0) (normr_ge0 (w t)) (ltW ts) (bound_w t).
  apply: le_trans (ler_pM (mulr_ge0 (ltW t0) (normr_ge0 (w t))) (normr_ge0 _) htb rate_diff) _.
  by rewrite /C -addrC lerDr ler01.
- have total_sub (f1 f2 : S -> S) : meas f1 -> meas f2 -> meas (fun t => f1 t-f2 t).
    move=> m1 m2; apply: (@measurable_function_graph_equivalent R S S lambda
      (partial_real_function_subtract (partial_function_total f1) (partial_function_total f2))).
    + move=> t z; split.
      * by move=> [[v1 v2] [[<- <-] equal]].
      * by move=> equal; exists (f1 t,f2 t); split; first split.
    + exact: (@measurable_real_function_subtract R S lambda hL _ _ m1 m2).
  have total_mult (f1 f2 : S -> S) : meas f1 -> meas f2 -> meas (fun t => f1 t*f2 t).
    move=> m1 m2; apply: (@measurable_function_graph_equivalent R S S lambda
      (partial_real_function_multiply (partial_function_total f1) (partial_function_total f2))).
    + move=> t z; split.
      * by move=> [[v1 v2] [[<- <-] equal]].
      * by move=> equal; exists (f1 t,f2 t); split; first split.
    + exact: (@measurable_real_function_multiply R S lambda hL _ _ m1 m2).
  have continuous_meas (f1 : S -> S) : continuous f1 -> meas f1.
    move=> hf; exact: (@borel_map_measure_measurable R S S lambda f1 hL (lebesgue_scalar_borel_regular R)
      (continuous_borel_function hf)).
  have reciprocal : meas (fun t : S => t^-1).
    exact: (@borel_map_measure_measurable R S S lambda _ hL (lebesgue_scalar_borel_regular R) (@real_reciprocal_borel R)).
  have constant : meas (fun t : S => (k%:R : S)) by apply: continuous_meas=> t; exact: cvg_cst.
  have product : meas (fun t : S => t*w t).
    apply: continuous_meas=> t; exact: (@continuousM R S id w t cvg_id (compact_w.1 t)).
  have difference := total_sub _ _ measurable_rate (total_mult _ _ constant reciprocal).
  have full := total_mult _ _ product difference.
  have measurable_J := @borel_regular_borel_measurable R S lambda hL (lebesgue_scalar_borel_regular R)
    J (@half_open_interval_borel R r s).
  have cut := @measurable_zero_extension R S S lambda hL 0 J _ measurable_J full.
  apply: (measurable_function_graph_equivalent _ cut)=> t z.
  rewrite partial_function_zero_extension_graph /allard_radial_interval_derivative /left_half_open_integrand /=.
  case: ifP=> inside; split.
  + by move=> [[_ eq]|[bad _]]; [exact: eq|exfalso; apply: bad].
  + by move=> eq; left; split.
  + by move=> [[bad _]|[_ ->]].
  + by move=> <-; right; split.
- have ae_factor := @allard_radial_weighted_factor_derivative R k r s u rate r0 derivative_u.
  have null_s := lebesgue_scalar_singleton s.
  have exceptional := @measure_null_union R S lambda hL [set s] _ null_s ae_factor.
  apply: (@allard_radial_factor_prefix_integrals R r s L h allard_radial_interval_derivative rs L0 lipschitz_h).
  apply: (@measure_null_subset R S lambda hL _ _ _ exceptional)=> t [in_I bad].
  have /andP [rt ts] := in_I.
  case: (eqVneq t s)=> [->|ne]; first by left.
  right; split; first exact: in_I.
  move=> good; apply: bad.
  have t_s : t < s by rewrite lt_neqAle ne ts.
  change (has_real_curve_derivative h t (allard_radial_interval_derivative t)).
  by rewrite /allard_radial_interval_derivative /left_half_open_integrand rt t_s (w_value t in_I).
Qed.

End RadialIntervalDerivative.
