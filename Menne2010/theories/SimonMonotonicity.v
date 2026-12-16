(** Simon (1983), Lectures on geometric measure theory, 17.3–17.4 and the
    inequality 18.3 used in the proof of 18.6 (p. 94: “the formula 18.3 is
    actually valid here for all 0 < σ < ρ < ∞”), in the form needed for
    Menne (2009), Theorem 2.2: for a varifold V on R^N whose total first
    variation is a Radon measure, every a ∈ R^N and 0 < r < s,

        r^{-k} ‖V‖ B(a,r) ≤ s^{-k} ‖V‖ B(a,s) + ∫_r^s t^{-k-1} ν(t) dt,
        |ν(t)| ≤ t ‖δV‖ B(a,t),

    where ν(t) = δV(χ_{B(a,t)}(x) (x − a)) is the radial moment of δV. In
    particular the integrand is bounded by t^{-k} ‖δV‖ B(a,t), which is
    Simon's inequality with ‖δV‖ in place of |H| μ_V.

    Route (divergence from Simon, who uses smooth radial cut-offs in 17.3):
    the identity is obtained from the radial distribution identity of
    Allard (1972), proof of 5.1(1), p. 445, formalised in allard1972
    (AllardRadialMonotonicity.v), with the integrating factor t^{-k-1} in
    place of Allard's t^{-k-1} exp u(t). The proof of
    [simon_radial_identity_at_origin] follows the proof of
    [allard_radial_identity_core] with rate q = 0 and keeps the moment
    term instead of cancelling it; no lower bound on ‖V‖ B(a,r) is
    needed. The local lemma [simon_bounded_rate_summable] is a copy of the
    local lemma [allard_radial_bounded_rate_summable] of that file. The
    centre a is reduced to 0 by the translation of AllardRadialTranslation.v.
    Closed balls B(a,t) are [metric_closed_ball]; the integral over [r,s]
    is that of Federer 2.4.10 for L^1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP RealMetricBackground MetricClosedBalls LebesgueScalarMeasure
  CumulativeIntegrationByParts MeasureUP MeasureBasic MeasureSupport MeasureSubsetIntegral
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  MeasurableGraphEquivalence MeasurableTotalBasic ExtendedFiniteProjectionBorel
  ExtendedRealOrderTopology RadonMeasureUP RealPowerSuccessor RealPowerNaturalHausdorff
  RealPowerContinuity RealExponentialUP RealExponentialSealed PartialZeroExtension
  EuclideanLebesgueHaar StieltjesDaniellIntegral IntervalBumpFunctions RadonBorelRegularity
  MeasureAlmostUP MeasureAlmostBasic MeasurableZeroExtension CharacteristicFunctionUP
  CharacteristicFunctionConstruction BoundedSubsetSummability BVCurveMeasurable TopologicalBorel
  BorelFunctionUP BorelRegularMeasureUP MeasurableRealEmbedding MeasureConullZeroIntegral
  BorelFunctionBasic EuclideanClosedBallCompact MeasureIntegralComparison
  PartialExtendedOrderLoci SummableRealArithmetic SubsetIntegralNullReplacement MeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialCumulativeMeasures AllardRadialVariationCumulative AllardRadialCumulativeTest
  AllardRadialCumulativeDensity AllardRadialDerivativeCumulative AllardRadialDistributionBalance
  AllardRadialMeasureData AllardRadialLogarithmicRate AllardRadialRateIntegrability
  AllardRadialLogPrimitive AllardRadialPrimitiveBound AllardRadialIntegratingFactor
  AllardRadialFactorDerivative AllardRadialFactorLipschitz AllardRadialCompactFactor
  AllardRadialIntervalDerivative AllardRadialBoundedDerivativeMeasures AllardRadialIntervalParts
  AllardRadialIntervalBalance AllardRadialEndpointBalance AllardRadialHalfOpenBorel
  AllardRadialAnnulusIntegral AllardRadialStieltjesIdentity AllardRadialKappa
  AllardRadialNormalDensity AllardRadialFirstVariation AllardRadialStationaryMoment
  AllardRadialVariationBound AllardRadialExponentialComparison AllardRadialMonotonicity
  AllardRadialTranslation AllardMonotonicityIdentity AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SimonRadialIdentity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation radius := (@allard_bundle_radius R n k).
Variable V : set GB -> \bar R.
Variables r s : R.
Local Notation variation := (total_first_variation V).
Local Notation mass := (allard_radial_mass_measure V).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation mu t := (fine (varifold_weight V (cb t))).
Local Notation I := [set t : S | (r <= t) && (t <= s)].
Local Notation nu eta t := (allard_radial_variation_cumulative eta variation t).
Local Notation rate eta := (fun t : S => nu eta t/(t*mu t)).
Local Notation annulus u := (fun z : GB =>
  if (r < radius z) && (radius z <= s)
  then ((radius z)^+k.+2)^-1 * exp (u (radius z)) * N ((idE-(set_val z.2 : Hom E E)) z.1)^+2
  else 0).
Local Notation annulus0 := (fun z : GB =>
  if (r < radius z) && (radius z <= s)
  then ((radius z)^+k.+2)^-1 * N ((idE-(set_val z.2 : Hom E E)) z.1)^+2
  else 0).

(** A bounded measurable rate is summable on the compact radial interval;
    a copy of the local lemma of AllardRadialMonotonicity.v. *)
Local Lemma simon_bounded_rate_summable (q : S -> R) (M : R) :
  0 <= M -> is_measure_measurable_function lambda (real_total_integrand q) ->
  (forall t : S, I t -> `|q t| <= M) ->
  is_measure_summable lambda (partial_function_zero_extension 0%E I (real_total_integrand q)).
Proof.
move=> M0 measurable_q bounded.
pose f := real_total_integrand q.
pose g := partial_function_zero_extension 0%E I f.
have radon_L := allard_scalar_lebesgue_radon R.
have compact_I : @compact S I := @segment_compact R r s.
have measurable_I := radon_compact_measurable hL radon_L compact_I.
have finite_I := radon_compact_finite radon_L compact_I.
have [chi spec] := @characteristic_function_exists R S I.
have meas_g := @measurable_zero_extension R S (extended_real_line R) lambda hL 0%E I f
  measurable_I measurable_q.
apply: (@bounded_supported_partial_summable R S lambda g I chi M hL measurable_I finite_I spec M0
  meas_g).
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
case: (pselect (I t))=> inside.
- exists (q t); split.
  + rewrite /g partial_function_zero_extension_graph; left; split; first exact: inside.
    by rewrite /f real_total_integrand_graph.
  + by rewrite (characteristic_on_set spec inside) mulr1; exact: bounded.
- exists 0; split.
  + by rewrite /g partial_function_zero_extension_graph; right; split.
  + by rewrite (characteristic_off_set spec inside) mulr0 normr0.
Qed.

(** Source for [simon_radial_identity_at_origin]: Allard (1972), proof
    of 5.1(1), p. 445, with the integrating factor t^{-k-1}, centred at 0;
    Simon (1983), 17.3, with ‖δV‖ in place of the mean curvature: for
    0 < r < s,
      s^{-k} ‖V‖ B(0,s) − r^{-k} ‖V‖ B(0,r) + ∫_{[r,s)} t^{-k-1} ν(t) dt
        = ∫_{r < |x| ≤ s} |x|^{-k-2} |S_perp(x)|^2 dV(x,S),
    where ν is the radial moment of δV for the polar field η of 4.3(2).
    Supporting result (proof step). *)
Theorem simon_radial_identity_at_origin :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  exists (eta : E -> E) (Bm c : R),
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function variation
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      is_measure_integral lambda (real_total_integrand
        (left_half_open_integrand r s (fun t => nu eta t / t ^+ k.+1))) Bm%:E,
      is_measure_integral V (real_total_integrand annulus0) c%:E &
      (s ^+ k)^-1 * mu s - (r ^+ k)^-1 * mu r + Bm = c ].
Proof.
move=> is_V radon_Vdelta r0 rs.
have [eta [bound_eta meas_eta _ [distribution _]]] :=
  allard_radial_distribution_balance_with_measures is_V radon_Vdelta.
pose q := fun _ : S => 0 : R.
pose M : R := 1.
have M0 : 0 < M := ltr01.
have bound (t : S) : I t -> `|q t| <= M by rewrite normr0 ler01.
have measurable_rate : is_measure_measurable_function lambda (real_total_integrand q).
  have raw := @borel_map_measure_measurable R S S lambda (fun _ : S => (0 : S)) hL
    (lebesgue_scalar_borel_regular R) (continuous_borel_function (@cst_continuous _ _ (0 : S))).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hL raw))=> t z.
  by rewrite real_total_integrand_graph.
have [mass_data _ _] := allard_radial_measure_data is_V radon_Vdelta bound_eta meas_eta.
have mass_radius t : C mass t = mu t.
  by rewrite /C (allard_radial_cumulative_measuresE V t).1.
have summable := simon_bounded_rate_summable (ltW M0) measurable_rate bound.
have raw_rate : @is_measure_measurable_function R S S lambda (partial_function_total q).
  have raw_extended : @is_measure_measurable_function R S (extended_real_line R) lambda
      (partial_function_total (fun t : S => (q t)%:E)).
    apply: (@measurable_function_graph_equivalent R S (extended_real_line R) lambda _ _ _
      measurable_rate)=> t z.
    by rewrite real_total_integrand_graph.
  exact: (@measurable_total_borel_postcomposition R S (extended_real_line R) S lambda hL
    (fun t : S => (q t)%:E) (fun u' => (fine u' : S)) raw_extended
    (@extended_finite_projection_borel R)).
have [u [u_r0 _ integrals derivative_u]] := @allard_radial_log_primitive R r s q (ltW rs) summable.
have lip_u := @allard_radial_log_primitive_lipschitz R r s M u q M0
  (fun t lo hi => bound t (introT andP (conj lo hi))) integrals.
have lip_u_segment (x y : S) : I x -> I y -> `|u x-u y| <= M * `|x-y|.
  by move=> /andP [rx xs] /andP [ry ys]; exact: lip_u x y rx xs ry ys.
have [L [L0 lip_factor]] :=
  @allard_radial_weighted_factor_lipschitz R k r s M u r0 (ltW rs) (ltW M0) lip_u_segment.
have [w [compact_w w_value]] := @allard_radial_compact_factor R k r s L u r0 (ltW rs) L0 lip_factor.
pose d := @allard_radial_interval_derivative R k r s q w.
have [zero_left [Bd [B0 bound_d]] meas_d integral_d] :=
  @allard_radial_interval_derivative_laws R k r s L M u q w r0 rs L0 (ltW M0)
    raw_rate bound compact_w w_value lip_factor derivative_u.
have [[mP rP] [mQ rQ] mp mq] := @allard_radial_bounded_derivative_measures R d Bd B0 bound_d meas_d.
pose f := @allard_radial_factor R k u.
pose h t := t*f t.
have cumul_d := @allard_radial_signed_derivative_cumulative R d r s h mP rP mQ rQ mp mq
  zero_left integral_d.
have [K [J [integral_K integral_J endpoints]]] := @allard_radial_interval_parts R r s mass h d
  (mass_data.1) (mass_data.2.1) (mass_data.2.2) mP rP mQ rQ mp mq (ltW rs) cumul_d.
have [A [K' [a [integral_A integral_K' integral_a collapse]]]] :=
  @allard_radial_distribution_interval_balance R n k V eta r s w is_V radon_Vdelta bound_eta
    meas_eta distribution r0 compact_w.
have replace_f (v : S -> R) :
    left_half_open_integrand r s (fun t => w t * v t) =
    left_half_open_integrand r s (fun t => f t * v t).
  apply: funext=> t; rewrite /left_half_open_integrand; case: ifP=> // /andP [rt ts].
  by rewrite (w_value t (introT andP (conj rt (ltW ts)))).
have replace_h : right_half_open_integrand r s (fun t : S => t*w t) =
    right_half_open_integrand r s h.
  apply: funext=> t; rewrite /right_half_open_integrand; case: ifP=> // /andP [rt ts].
  by rewrite (w_value t (introT andP (conj (ltW rt) ts))).
rewrite replace_h in integral_K'.
have K_eq := EFin_inj (measure_integral_unique integral_K' integral_K).
rewrite K_eq in collapse.
rewrite replace_f in integral_A.
have mass_fun : C mass = (fun t : S => mu t) by apply: funext=> t; exact: mass_radius.
rewrite mass_fun in integral_A integral_J endpoints.
have derivative_J :
    left_half_open_integrand r s (fun t => mu t*d t) =
    left_half_open_integrand r s (fun t => mu t*(t*f t*(q t-k%:R/t))).
  apply: funext=> t; rewrite /left_half_open_integrand /d /allard_radial_interval_derivative
    /left_half_open_integrand.
  case: ifP=> // in_J; rewrite ?in_J.
  have /andP [rt ts] := in_J.
  by rewrite (w_value t (introT andP (conj rt (ltW ts)))).
rewrite derivative_J in integral_J.
have endpoints2 : K+J = s*f s*mu s-r*f r*mu r by rewrite endpoints /h; ring.
have u_zero (t : S) : I t -> u t = 0.
  move=> /andP [rt ts]; apply: EFin_inj.
  apply: (measure_integral_unique (integrals t rt ts)).
  apply: (measure_almost_zero_integral hL).
  apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> y _.
  rewrite /= partial_function_zero_extension_graph real_total_integrand_graph.
  match goal with |- (?A y /\ _) \/ _ => by case: (pselect (A y))=> inside_y; [left | right] end.
have f_value (t : S) : I t -> f t = (t ^+ k.+1)^-1.
  move=> inside; have /andP [rt _] := inside; have t0 := lt_le_trans r0 rt.
  rewrite /f /allard_radial_factor (u_zero t inside).
  rewrite (real_exponential_zero (@RealExponential.laws R)) mulr1.
  by rewrite (real_power_negative_exponent _ t0) real_power_natural_exponent ?ltW.
have difference := real_total_integral_subtract hL integral_A integral_J.
exists eta, (A - J), a; split=> //.
- apply: (measure_integral_graph_equivalent _ difference)=> t z.
  rewrite !real_total_integrand_graph /left_half_open_integrand.
  case: ifP=> [/andP [rt ts] | _]; last by rewrite subr0.
  have inside : I t by rewrite /= rt ltW.
  have t0 : t != 0 by rewrite gt_eqF // (lt_le_trans r0 rt).
  have value : f t * (nu eta t - k%:R * mu t) - mu t * (t * f t * (q t - k%:R / t)) =
      nu eta t / t ^+ k.+1.
    by rewrite /q (f_value t inside); field; rewrite expf_neq0.
  by rewrite value.
- have borel_profile := @allard_radial_half_open_borel R r s w compact_w.1.
  have normal_integral := (@allard_radial_normal_integral_transport R n k V _ is_V
    borel_profile a%:E).1 integral_a.
  have profile z : right_half_open_integrand r s w (radius z) * @radial_normal_term R n k z =
      annulus u z.
    rewrite -(allard_radial_annulus_profile r s u z).
    rewrite /right_half_open_integrand; case: ifP=> // /andP [rt ts].
    have t0 := lt_trans r0 rt.
    rewrite (w_value _ (introT andP (conj (ltW rt) ts))).
    by rewrite /f /allard_radial_factor (real_power_negative_exponent _ t0)
      real_power_natural_exponent ?ltW.
  have integral_u : is_measure_integral V (real_total_integrand (annulus u)) a%:E.
    apply: (measure_integral_graph_equivalent _ normal_integral)=> z v.
    by rewrite !real_total_integrand_graph profile.
  apply: (measure_integral_graph_equivalent _ integral_u)=> z v.
  rewrite !real_total_integrand_graph; case: ifP=> // /andP [rz zs].
  have z_inside : I (radius z) by rewrite /= (ltW rz) zs.
  by rewrite (u_zero _ z_inside) (real_exponential_zero (@RealExponential.laws R)) mulr1.
- have s_inside : I s by rewrite /= lexx (ltW rs).
  have r_inside : I r by rewrite /= lexx (ltW rs).
  move: endpoints2 collapse; rewrite (f_value s s_inside) (f_value r r_inside).
  have s0 : s != 0 by rewrite gt_eqF // (lt_trans r0 rs).
  have r0' : r != 0 by rewrite gt_eqF.
  have es : s * (s ^+ k.+1)^-1 = (s ^+ k)^-1 by rewrite exprS invfM mulrA mulfV // mul1r.
  have er : r * (r ^+ k.+1)^-1 = (r ^+ k)^-1 by rewrite exprS invfM mulrA mulfV // mul1r.
  rewrite es er => endpoints2 collapse; lra.
Qed.

End SimonRadialIdentity.

Section SimonMonotonicity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation cb := (@metric_closed_ball R X).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation radius := (@allard_bundle_radius R n k).

(** Source for [simon_monotonicity_at_origin]: Simon (1983), 17.3 and
    18.3, with ‖δV‖ in place of |H| μ_V, centred at 0: for 0 < r < s
    there is a summable h with h(t) ≤ t^{-k} ‖δV‖ B(0,t) for t > 0
    (namely h(t) = t^{-k-1} ν(t)) and
    r^{-k} ‖V‖ B(0,r) ≤ s^{-k} ‖V‖ B(0,s) + ∫_{[r,s]} h dL^1.
    Supporting result. *)
Theorem simon_monotonicity_at_origin (V : set GB -> \bar R) (r s : R) :
  is_varifold V -> is_radon_measure (total_first_variation V) -> 0 < r -> r < s ->
  exists (h : R -> R) (Bm : R),
    [/\ forall t, 0 < t -> h t <= fine (total_first_variation V (cb 0 t)) / t ^+ k,
      is_measure_subset_integral lambda `[r, s] (real_total_integrand h) Bm%:E &
      fine (varifold_weight V (cb 0 r)) / r ^+ k <=
        fine (varifold_weight V (cb 0 s)) / s ^+ k + Bm].
Proof.
move=> is_V radon_V r0 rs.
have [eta [Bm [c [bound_eta meas_eta integral_B integral_c balance]]]] :=
  @simon_radial_identity_at_origin R n k V r s is_V radon_V r0 rs.
pose h t := allard_radial_variation_cumulative eta (total_first_variation V) t / t ^+ k.+1.
exists h, Bm; split.
- move=> t t0.
  have moment := @allard_radial_variation_cumulative_bound R n (total_first_variation V) eta t
    (total_first_variation_is_measure is_V) radon_V bound_eta meas_eta t0.
  have tk0 : 0 < t ^+ k.+1 := exprn_gt0 _ t0.
  have t_neq : t != 0 by rewrite gt_eqF.
  apply: le_trans (_ : t * fine (total_first_variation V (cb 0 t)) / t ^+ k.+1 <= _).
    by rewrite ler_pM2r ?invr_gt0 //; exact: le_trans (ler_norm _) moment.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite exprS; field; rewrite ?expf_neq0.
- have half : is_measure_subset_integral lambda `[r, s[ (real_total_integrand h) Bm%:E.
    apply: (measure_integral_graph_equivalent _ integral_B)=> t z.
    rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
    rewrite /left_half_open_integrand /= in_itv /=.
    case: ifP=> _; split.
    + by move=> <-; left.
    + by case=> [[_ <-] | [nA _]].
    + by move=> <-; right.
    + by case=> [[] | [_ ->]].
  apply: (subset_integral_null_replacement hL (lebesgue_scalar_singleton s) _ half).
  move=> t /= nts; rewrite !in_itv /=; split=> /andP [-> ts] /=; first exact: ltW.
  by rewrite lt_neqAle ts andbT; apply/eqP=> ts'; apply: nts.
- have c0 : 0 <= c.
    apply: (allard_real_integral_ge0 (varifold_measure is_V) _ integral_c)=> z.
    case: ifP=> // /andP [rz _].
    have z0 : 0 < radius z := lt_trans r0 rz.
    by apply: mulr_ge0; [rewrite invr_ge0 exprn_ge0 // ltW | exact: sqr_ge0].
  rewrite [_ / r ^+ k]mulrC [_ / s ^+ k]mulrC.
  move: balance c0; set x := fine _; set y := fine _; set p := _^-1; set q := _^-1.
  move=> balance c0; lra.
Qed.

(** Source for [simon_monotonicity]: Simon (1983), 17.3 and 18.3
    (“valid for all 0 < σ < ρ < ∞”, p. 94), with ‖δV‖ in place of
    |H| μ_V, for a varifold V on R^n whose total first variation is a
    Radon measure, at any centre a: for 0 < r < s there is a summable h
    with h(t) ≤ t^{-k} ‖δV‖ B(a,t) for t > 0 and
    r^{-k} ‖V‖ B(a,r) ≤ s^{-k} ‖V‖ B(a,s) + ∫_{[r,s]} h dL^1.
    Direct formalisation (in the form of a summable minorant). *)
Theorem simon_monotonicity (V : set GB -> \bar R) (a : X) (r s : R) :
  is_varifold V -> is_radon_measure (total_first_variation V) -> 0 < r -> r < s ->
  exists (h : R -> R) (Bm : R),
    [/\ forall t, 0 < t -> h t <= fine (total_first_variation V (cb a t)) / t ^+ k,
      is_measure_subset_integral lambda `[r, s] (real_total_integrand h) Bm%:E &
      fine (varifold_weight V (cb a r)) / r ^+ k <=
        fine (varifold_weight V (cb a s)) / s ^+ k + Bm].
Proof.
move=> is_V radon_V r0 rs.
have is_W := allard_centred_varifold_is_varifold a is_V.
have radon_W := allard_centred_total_variation_radon a is_V radon_V.
have variationE t : total_first_variation (allard_centred_varifold a V) (cb 0 t) =
    total_first_variation V (cb a t).
  by rewrite (allard_centred_total_variation a is_V) /measure_pushforward allard_shift_ball.
have [h [Bm [h_bound integral mono]]] := simon_monotonicity_at_origin is_W radon_W r0 rs.
exists h, Bm; split; last 1 first.
- move: mono; rewrite !allard_centred_ball_weight; exact.
- by move=> t t0; rewrite -variationE; exact: h_bound.
- exact: integral.
Qed.

End SimonMonotonicity.
