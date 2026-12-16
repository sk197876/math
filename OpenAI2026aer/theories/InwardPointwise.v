(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    Pointwise estimates for the inward derivatives of P and Z in the
    three ranges of P. The time s is -log r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import FrequencyBounds InwardErrors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardPointwise.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_frequency_threshold]: blueprint in:bootstrap,
    the constant K in eq:in:largefrequency. *)
Definition aer_frequency_threshold (m C : R) := 64*C^+2*(64+4 * m).

(** Source for [aer_frequency_threshold_large]: blueprint in:bootstrap.
    K is at least one and dominates the constant in the absolute
    collar inequality. *)
Lemma aer_frequency_threshold_large (m C : R) :
  0 <= m -> 1 <= C -> 1 <= aer_frequency_threshold m C /\ 8*C <= aer_frequency_threshold m C.
Proof.
move=> m0 C1.
have sq : C <= C^+2 by rewrite expr2; nra.
have step := ler_wpM2l (sqr_ge0 C) (ltac:(by lra) : 64 <= 64+4 * m).
rewrite /aer_frequency_threshold; split; lra.
Qed.

Variables m C s T e P N w v h : R.
Local Notation u := (aer_inward_error s).
Local Notation K := (aer_frequency_threshold m C).
Local Notation data := (aer_frequency_estimates m C (E (-s)) (T^+20)^-1 e P N w v h).
Local Notation reduced := (aer_reduced_frequency_estimates m C u (C*(T^+20)^-1) e P N w v h).
Hypotheses (m0 : 0 <= m) (C1 : 1 <= C)
  (errors : aer_scale_errors C s T e) (frequency : data).

(** Source for [aer_error_below_fourth_power]: blueprint in:bootstrap.
    The same bound u controls the errors after multiplication by any
    parameter between one and T to the fourth power. *)
Lemma aer_error_below_fourth_power (p : R) :
  1 <= p -> p <= T^+4 -> e*(1+p) * p <= u /\ e * p <= u.
Proof.
move=> p1 pt.
have e0 := aer_scale_coefficient errors.
have p0 := le_trans ler01 p1.
have sum : 0 <= 1+p by lra.
have high : e*(1+p) * p <= u.
  apply: le_trans _ (aer_scale_eta errors).
  apply: (ler_pM (mulr_ge0 e0 sum) p0 _ pt).
  by rewrite ler_wpM2l // lerD2l.
split=> //.
have one : 1 <= 1+p by lra.
have := ler_wpM2r p0 (ler_wpM2l e0 one).
by rewrite mulr1; move=> smaller; exact: le_trans smaller high.
Qed.

(** Source for [aer_scaled_frequency_bounds]: blueprint in:bootstrap.
    Pass to the reduced bounds at sufficiently large inward times. *)
Lemma aer_scaled_frequency_bounds : reduced.
Proof.
have s1 := aer_scale_time errors.
have T1 := le_trans s1 (aer_scale_logarithm errors).
have e0 := aer_scale_coefficient errors.
have eu := (aer_error_below_fourth_power (lexx 1) (exprn_ege1 4 T1)).2.
rewrite mulr1 in eu.
apply: (aer_reduce_frequency_errors m0 C1 _ _ (andb_true_intro (conj e0 eu))
  (aer_scale_radius errors) (andP (aer_inward_error_bound s1)).2 frequency).
- rewrite (ltW (real_exponential_positive laws _)) /=.
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order; lra.
by rewrite invr_ge0 exprn_ge0; lra.
Qed.

(** Source for [aer_moderate_inward_derivative]: blueprint in:bootstrap,
    eq:in:moderatefrequency. We use T ≥ s to obtain the integrable
    coefficient 1/(4s squared) throughout the moderate range. *)
Lemma aer_moderate_inward_derivative :
  1 <= P -> P <= T^+4 -> P*h-v <= (s^-1)^+2 * P / 4.
Proof.
move=> P1 high.
have red := aer_scaled_frequency_bounds.
have GP := le_trans (ler_wpM2l (aer_signed_error red) high) (aer_scale_g errors).
have ep := (aer_error_below_fourth_power P1 high).1.
apply: le_trans (aer_moderate_frequency_derivative red P1 GP ep) _.
have nonneg := mulr_ge0 (sqr_ge0 s^-1) (le_trans ler01 P1).
rewrite /aer_inward_error; lra.
Qed.

Hypothesis threshold : K <= T^+2.

(** Source for [aer_radial_controls_mass]: blueprint in:bootstrap,
    eq:in:largefrequency. Use the same estimate with t = K and with
    t = T squared when the latter is below the absolute frequency. *)
Lemma aer_radial_controls_mass :
  K <= `|P| ->
  [ /\ (64+4 * m) * `|P| <= w^+2, w^+2/2 <= v &
    forall t, 0 <= t -> t <= T^+2 -> t <= `|P| -> t*`|P| <= 64*C^+2*w^+2 ].
Proof.
move=> high.
have red := aer_scaled_frequency_bounds.
have [K1 K8] := aer_frequency_threshold_large m0 C1.
have P1 := le_trans K1 high.
have t1 := le_trans K1 threshold.
have t4 : T^+2 <= T^+4.
  have := ler_wpM2l (sqr_ge0 T) t1.
  by rewrite mulr1 -exprD.
have eT := (aer_error_below_fourth_power t1 t4).2.
have bound t : 0 <= t -> t <= T^+2 -> t <= `|P| -> t*`|P| <= 64*C^+2*w^+2.
  move=> t0 small pt.
  apply: (aer_large_frequency_radial red (le_trans K8 high) t0 pt).
  have step := le_trans (ler_wpM2l (aer_scale_coefficient errors) small) eT.
  apply: le_trans step _; apply: le_trans (andP (aer_radius_error red)).2 _.
  lra.
have big := bound K (le_trans ler01 K1) threshold high.
have factor : 0 < 64*C^+2 by rewrite mulr_gt0 // exprn_gt0 //; exact: lt_le_trans ltr01 C1.
have radial : (64+4 * m)*`|P| <= w^+2.
  by rewrite -(ler_pM2l factor) mulrA.
split=> //.
apply: (aer_large_frequency_mass red P1).
have less : 64 <= 64+4 * m by rewrite lerDl mulr_ge0.
exact: (le_trans (ler_wpM2r (normr_ge0 P) less) radial).
Qed.

(** Source for [aer_negative_frequency_derivative]: blueprint
    in:bootstrap. On the lower excursion A and P both decrease inward. *)
Lemma aer_negative_frequency_derivative :
  P <= -K -> v > 0 /\ P*h-v < 0.
Proof.
move=> low.
have [K1 _] := aer_frequency_threshold_large m0 C1.
have P0 : P <= 0 by lra.
have high : K <= `|P| by rewrite (ler0_norm P0); lra.
have [radial derivative _] := aer_radial_controls_mass high.
rewrite (ler0_norm P0) in radial.
have neg : 0 <= -P by rewrite oppr_ge0.
have step := ler_wpM2l neg (aer_height_frequency_lower frequency).
have cost := mulr_ge0 m0 neg.
split; lra.
Qed.

(** Source for [aer_positive_frequency_derivative]: blueprint
    in:bootstrap. The two bounds give the monotonicity of Z and
    its quadratic growth on a final interval above T squared. *)
Lemma aer_positive_frequency_derivative :
  K <= P ->
  0 <= v/P-2 /\ (T^+2 <= P -> (256*C^+2)^-1*T^+2 <= v/P-2).
Proof.
move=> high.
have P1 := le_trans (aer_frequency_threshold_large m0 C1).1 high.
have P0 := lt_le_trans ltr01 P1.
have big : K <= `|P| by rewrite (gtr0_norm P0).
have [radial derivative charge] := aer_radial_controls_mass big.
rewrite (gtr0_norm P0) in radial charge.
have product := mulr_ge0 m0 (ltW P0).
have four : 2*P <= w^+2/4 by lra.
split; first by rewrite subr_ge0 ler_pdivlMr //; lra.
move=> major.
have bound := charge _ (sqr_ge0 T) (lexx _) major.
have factor : 0 < 256*C^+2 by rewrite mulr_gt0 // exprn_gt0 //; exact: lt_le_trans ltr01 C1.
have step : (256*C^+2)^-1*T^+2*P <= w^+2/4.
  by rewrite -mulrA mulrC ler_pdivrMr //; lra.
rewrite lerBrDl ler_pdivlMr // mulrDl; lra.
Qed.
End InwardPointwise.
