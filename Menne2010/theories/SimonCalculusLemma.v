(** Simon (1983), Lectures on geometric measure theory, Lemma 18.7, p. 93,
    in the modification used for Menne (2009), Theorem 2.2, p. 256 (“A
    slight modification of [17, Lemma 18.7, Theorem 18.6]”). Model proof:
    the lecture script GRW 2026Z, lecture 10, lem:simon-calculus.

    Simon's lemma states: suppose f, g are bounded and non-decreasing on
    (0, ∞) and

        1 ≤ sup_{0<σ<ρ_0} σ^{-n} f(σ),
        σ^{-n} f(σ) ≤ ρ^{-n} f(ρ) + ∫_0^ρ τ^{-n} g(τ) dτ  for 0 < σ < ρ < ∞;

    then there is ρ with 0 < ρ < ρ_0 = 2 f(∞)^{1/n} and
    f(5ρ) ≤ (1/2) 5^n ρ_0 g(ρ).

    Divergences, all recorded in Menne2010/README and the track notes.
    (1) Simon's proof bounds ∫_{ρ_0}^{5ρ_0} ρ^{-n} f(ρ) dρ by
    f(∞) ρ_0^{1-n}/(n-1) and is valid for n ≥ 2 only; Menne's 2.2 is
    for n ≥ 1. The proof below bounds this part by the length 4ρ_0/5 of
    the interval of integration and uses ρ_0 = c F^{1/n} for any c > 0
    with 13 < 3 c^n (c = 2 does not suffice for n = 1). (2) f(∞) is
    replaced by any positive upper bound F of f; Simon's case is
    F = f(∞) = lim_{ρ→∞} f(ρ). (3) As in the lecture script, the
    monotonicity hypothesis has ∫_σ^ρ in place of ∫_0^ρ (this is what the
    monotonicity formula gives, and the hypothesis is stronger), and the
    supremum is taken over [ε, ρ_0] for a suitable ε > 0, which keeps it
    finite; Simon's proof tacitly assumes the supremum over (0, ρ_0)
    finite. (4) In the monotonicity hypothesis ∫_σ^ρ τ^{-n} g(τ) dτ is
    replaced by the integral of any L^1 summable function h with
    h(τ) ≤ τ^{-n} g(τ) for σ ≤ τ ≤ ρ; Simon's hypothesis is the case
    h(τ) = τ^{-n} g(τ), and the boundedness of g, which Simon needs only
    for the existence of this integral, is not assumed. (5) The
    hypothesis 1 ≤ sup is written in its unfolded form: for every θ < 1
    there is σ ∈ (0, ρ_0) with θ < σ^{-n} f(σ).

    Integrals are those of Federer 2.4.10 for L^1: the hypothesis provides
    a real number I with ∫_{[σ,ρ]} τ^{-n} g(τ) dL^1 τ = I. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology ring lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueBoxes
  MeasureUP MeasureBasic MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialZeroExtension SummableRealFunctionUP SummableSubsetRestriction
  SubsetIntegralUpperConstant SubsetIntegralNullReplacement FiniteIntervalIntegralSplitting
  RealPower RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SimonCalculusLemma.
Variable R : realType.
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).

(** A finite segment integral restricts to finite integrals over
    subsegments (Federer 2.4.10). Supporting lemma. *)
Local Lemma segment_subintegral (h : R -> R) (a b c d I : R) :
  a <= c -> d <= b ->
  is_measure_subset_integral lambda `[a, b] (real_total_integrand h) I%:E ->
  exists J : R, is_measure_subset_integral lambda `[c, d] (real_total_integrand h) J%:E.
Proof.
move=> ac db integral_I.
have summable : is_measure_summable lambda
    (partial_function_zero_extension 0%E `[a, b] (real_total_integrand h)) by exists I.
have [J integral_J] := summable_measurable_zero_extension hL
  (lebesgue_scalar_segment_measurable c d) summable.
have sub x : `[c, d]%classic x -> `[a, b]%classic x.
  by rewrite /= !in_itv /= => /andP [cx xd]; rewrite (le_trans ac cx) (le_trans xd db).
exists J; apply: (measure_integral_graph_equivalent _ integral_J)=> x y.
rewrite !partial_function_zero_extension_graph; split.
- case=> [[cd_x] | ]; last by right.
  case=> [[_ hxy] | [nab_x _]]; first by left.
  by case: nab_x; exact: sub.
- case=> [[cd_x hxy] | ]; last by right.
  by left; split=> //; left; split=> //; exact: sub.
Qed.

(** If h ≤ C on the open segment (a, b) and C > 0, then
    ∫_{[a,b]} h dL^1 ≤ C (b − a); the endpoints are L^1 null.
    Supporting lemma. *)
Local Lemma segment_integral_upper (h : R -> R) (a b C J : R) :
  a <= b -> 0 < C -> (forall t, a < t -> t < b -> h t <= C) ->
  is_measure_subset_integral lambda `[a, b] (real_total_integrand h) J%:E ->
  J <= C * (b - a).
Proof.
move=> ab C0 bound integral_J.
have left_J : is_measure_subset_integral lambda `]a, b] (real_total_integrand h) J%:E.
  apply: (subset_integral_null_replacement hL (lebesgue_scalar_singleton a) _ integral_J).
  move=> x /= nxa; rewrite !in_itv /=; split=> /andP [ax ->]; rewrite andbT; last exact: ltW.
  by rewrite lt_neqAle ax andbT; apply/eqP=> xa; apply: nxa.
have open_J : is_measure_subset_integral lambda `]a, b[ (real_total_integrand h) J%:E.
  apply: (subset_integral_null_replacement hL (lebesgue_scalar_singleton b) _ left_J).
  move=> x /= nxb; rewrite !in_itv /=; split=> /andP [-> xb]; last exact: ltW.
  by rewrite lt_neqAle xb andbT; apply/eqP=> xb'; apply: nxb.
have upper := subset_integral_positive_constant_upper_bound hL
  (lebesgue_scalar_open_interval_measurable a b) C0 _ open_J.
have : (J%:E <= C%:E * lambda `]a, b[)%E.
  apply: upper=> x z; rewrite /= in_itv /= => /andP [ax xb] /real_total_integrand_graph <-.
  by rewrite lee_fin; exact: bound.
move=> /le_trans; move/(_ (C * (b - a))%:E); rewrite lee_fin; apply.
rewrite EFinM lee_pmul2l ?lte_fin // -lebesgue_scalar_segment //.
by apply: (measure_mono hL)=> x; rewrite /= !in_itv /= => /andP [ax xb]; rewrite !ltW.
Qed.

(** Source for [simon_18_7]: Simon (1983), Lemma 18.7, p. 93, modified
    as described in the header: if n ≥ 1, c > 0, 13 < 3 c^n, F > 0, f and
    g are non-decreasing on (0, ∞), f ≤ F,
    σ^{-n} f(σ) ≤ ρ^{-n} f(ρ) + ∫_σ^ρ h(τ) dτ for 0 < σ < ρ and some
    summable h with h(τ) ≤ τ^{-n} g(τ) for σ ≤ τ ≤ ρ, and
    sup_{0<σ<ρ_0} σ^{-n} f(σ) ≥ 1 with ρ_0 = c F^{1/n}, then
    f(5ρ) ≤ (1/2) 5^n ρ_0 g(ρ) for some ρ with 0 < ρ < ρ_0. Direct
    formalisation (modified constant; see header). *)
Theorem simon_18_7 (n : nat) (c F : R) (f g : R -> R) :
  (0 < n)%N -> 0 < c -> 13 < 3 * c ^+ n -> 0 < F ->
  (forall s t, 0 < s -> s <= t -> f s <= f t) ->
  (forall s t, 0 < s -> s <= t -> g s <= g t) ->
  (forall t, 0 < t -> f t <= F) ->
  (forall sigma rho, 0 < sigma -> sigma < rho ->
    exists (h : R -> R) (I : R),
      [/\ forall t, sigma <= t -> t <= rho -> h t <= g t / t ^+ n,
        is_measure_subset_integral lambda `[sigma, rho] (real_total_integrand h) I%:E &
        f sigma / sigma ^+ n <= f rho / rho ^+ n + I]) ->
  let rho0 := c * real_power F n%:R^-1 in
  (forall theta, theta < 1 ->
    exists2 sigma, 0 < sigma < rho0 & theta < f sigma / sigma ^+ n) ->
  exists2 rho, 0 < rho < rho0 & f (5 * rho) <= 5 ^+ n * rho0 * g rho / 2.
Proof.
move=> n0 c0 c_large F0 _ _ f_le_F monotonicity rho0 large_ratio.
have root0 : 0 < real_power F n%:R^-1 := real_power_strictly_positive _ F0.
have rho00 : 0 < rho0 by rewrite mulr_gt0.
have root_n : real_power F n%:R^-1 ^+ n = F.
  rewrite -real_power_natural_exponent; last exact: real_power_nonnegative.
  rewrite real_power_positive_iterate ?invr_gt0 ?ltr0n ?(ltW F0) //.
  by rewrite mulVf ?pnatr_eq0 -?lt0n // real_power_one_exponent // ltW.
have cn0 : 0 < c ^+ n := exprn_gt0 _ c0.
pose K := (c ^+ n)^-1.
have K0 : 0 < K by rewrite invr_gt0.
have F_rho0 : F / rho0 ^+ n = K.
  by rewrite exprMn root_n invfM mulrA mulrC mulrA mulVf ?gt_eqF // mul1r.
have K_small : 13 / 3 * K < 1.
  rewrite /K -[13 / 3 * _]/(13 / 3 / c ^+ n) ltr_pdivrMr // mul1r.
  by rewrite ltr_pdivrMr // mulrC.
apply: contrapT=> no_rho.
have small t : 0 < t -> t < rho0 -> g t / t ^+ n < 2 / rho0 * (f (5 * t) / (5 * t) ^+ n).
  move=> t0 t_rho0.
  have tn0 : 0 < t ^+ n := exprn_gt0 _ t0.
  have lt : 5 ^+ n * rho0 * g t / 2 < f (5 * t).
    rewrite ltNge; apply/negP=> le; apply: no_rho.
    by exists t=> //; apply/andP.
  have five0 : 0 < 5 ^+ n :> R by rewrite exprn_gt0.
  have lt' : g t < f (5 * t) * 2 / (5 ^+ n * rho0).
    rewrite ltr_pdivlMr ?mulr_gt0 // mulrC.
    by rewrite ltr_pdivrMr // in lt.
  apply: lt_le_trans (_ : f (5 * t) * 2 / (5 ^+ n * rho0) / t ^+ n <= _).
    by rewrite ltr_pM2r ?invr_gt0.
  rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite exprMn.
  by field; rewrite ?gt_eqF ?exprn_gt0 ?mulr_gt0.
pose theta := (1 + 13 / 3 * K) / 2.
have theta_lt1 : theta < 1 by rewrite /theta; lra.
have [eps /andP [eps0 eps_rho0] theta_eps] := large_ratio theta theta_lt1.
pose T := [set f t / t ^+ n | t in [set t | eps <= t <= rho0]].
have T_ub : ubound T (F / eps ^+ n).
  move=> _ [t /andP [eps_t t_rho0] <-].
  have t0 : 0 < t := lt_le_trans eps0 eps_t.
  apply: le_trans (_ : F / t ^+ n <= _).
    by rewrite ler_pM2r ?invr_gt0 ?exprn_gt0 // f_le_F.
  rewrite ler_pM2l // lef_pV2 ?posrE ?exprn_gt0 //.
  by rewrite lerXn2r ?nnegrE // ltW.
have T_eps : T (f eps / eps ^+ n) by exists eps=> //; rewrite /= lexx ltW.
have T_sup : has_sup T by split; [exists (f eps / eps ^+ n) | exists (F / eps ^+ n)].
pose s := sup T.
have theta_s : theta < s := lt_le_trans theta_eps (ub_le_sup T_sup.2 T_eps).
have s0 : 0 < s by apply: lt_trans theta_s; rewrite /theta; lra.
have in_T t : eps <= t -> t <= rho0 -> f t / t ^+ n <= s.
  by move=> eps_t t_rho0; apply: (ub_le_sup T_sup.2); exists t=> //; apply/andP.
have far t : rho0 <= 5 * t -> f (5 * t) / (5 * t) ^+ n <= K.
  move=> rho0_t; have t0 : 0 < 5 * t := lt_le_trans rho00 rho0_t.
  apply: le_trans (_ : F / (5 * t) ^+ n <= _).
    by rewrite ler_pM2r ?invr_gt0 ?exprn_gt0 // f_le_F.
  rewrite -F_rho0 ler_pM2l // lef_pV2 ?posrE ?exprn_gt0 //.
  by rewrite lerXn2r ?nnegrE // ltW.
have upper_part (h : R -> R) (a J : R) : rho0 <= 5 * a -> a <= rho0 ->
    (forall t, a < t -> t < rho0 -> h t <= g t / t ^+ n) ->
    is_measure_subset_integral lambda `[a, rho0] (real_total_integrand h) J%:E ->
    J <= 8 / 5 * K.
  move=> rho0_a a_rho0 h_g integral_J.
  have C0 : 0 < 2 / rho0 * K by rewrite !mulr_gt0 ?invr_gt0.
  have a0 : 0 < a.
    by apply: lt_le_trans (_ : rho0 / 5 <= a); [rewrite divr_gt0 | lra].
  have bound t : a < t -> t < rho0 -> h t <= 2 / rho0 * K.
    move=> a_t t_rho0; have t0 : 0 < t := lt_trans a0 a_t.
    apply: le_trans (h_g t a_t t_rho0) _.
    apply: ltW; apply: lt_le_trans (small t t0 t_rho0) _.
    rewrite ler_pM2l ?mulr_gt0 ?invr_gt0 //; apply: far; lra.
  apply: le_trans (segment_integral_upper a_rho0 C0 bound integral_J) _.
  have : rho0 - a <= 4 / 5 * rho0 by lra.
  move=> /(ler_wpM2l (ltW C0)) /le_trans; apply.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; rewrite gt_eqF.
have key sigma : eps <= sigma -> sigma <= rho0 ->
    f sigma / sigma ^+ n <= 13 / 5 * K + 2 / 5 * s.
  move=> eps_sigma sigma_rho0; have sigma0 : 0 < sigma := lt_le_trans eps0 eps_sigma.
  have [sigma_eq | sigma_lt] := eqVneq sigma rho0.
    rewrite sigma_eq; apply: le_trans (_ : K <= _); last lra.
    by rewrite -F_rho0 ler_pM2r ?invr_gt0 ?exprn_gt0 // f_le_F.
  have sigma_lt' : sigma < rho0 by rewrite lt_neqAle sigma_lt.
  have [h [I [h_g integral_I mono]]] := monotonicity sigma rho0 sigma0 sigma_lt'.
  apply: le_trans mono _.
  have rho0_K : f rho0 / rho0 ^+ n <= K.
    by rewrite -F_rho0 ler_pM2r ?invr_gt0 ?exprn_gt0 // f_le_F.
  suff : I <= 8 / 5 * K + 2 / 5 * s by lra.
  have [far_sigma | near_sigma] := leP rho0 (5 * sigma).
    have bound_I := upper_part h sigma I far_sigma sigma_rho0
      (fun t st tr => h_g t (ltW st) (ltW tr)) integral_I.
    lra.
  pose u := rho0 / 5.
  have sigma_u : sigma <= u by rewrite /u; lra.
  have u_rho0 : u <= rho0 by rewrite /u; lra.
  have [I1 integral_I1] := segment_subintegral (lexx sigma) u_rho0 integral_I.
  have [I2 integral_I2] := segment_subintegral sigma_u (lexx rho0) integral_I.
  have split_I := finite_lebesgue_interval_integral_split sigma_u u_rho0 integral_I
    integral_I1 integral_I2.
  have bound2 := upper_part h u I2 (ltac:(rewrite /u; lra)) u_rho0
    (fun t ut tr => h_g t (ltW (le_lt_trans sigma_u ut)) (ltW tr)) integral_I2.
  have C0 : 0 < 2 / rho0 * s by rewrite !mulr_gt0 ?invr_gt0.
  have bound1 : I1 <= 2 / rho0 * s * (u - sigma).
    apply: (segment_integral_upper sigma_u C0 _ integral_I1)=> t sigma_t t_u.
    have t0 : 0 < t := lt_trans sigma0 sigma_t.
    apply: le_trans (h_g t (ltW sigma_t) (ltW (lt_le_trans t_u u_rho0))) _.
    apply: ltW; apply: lt_le_trans (small t t0 _) _; first by rewrite /u in t_u; lra.
    rewrite ler_pM2l ?divr_gt0 //; apply: in_T; rewrite /u in t_u; lra.
  have : 2 / rho0 * s * (u - sigma) <= 2 / 5 * s.
    apply: le_trans (_ : 2 / rho0 * s * u <= _).
      by apply: ler_wpM2l; [exact: ltW | lra].
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /u; field; rewrite gt_eqF.
  lra.
have s_le : s <= 13 / 5 * K + 2 / 5 * s.
  apply: ge_sup; first by exists (f eps / eps ^+ n).
  by move=> _ [t /andP [eps_t t_rho0] <-]; exact: key.
have : 13 / 3 * K < theta by rewrite /theta; lra.
lra.
Qed.

End SimonCalculusLemma.
