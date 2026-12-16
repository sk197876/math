(** OpenAI (2026), Lemma 4.1. Quadratic decay of the
    one-dimensional Gaussian and its first two derivatives,
    uniformly on every compact interval of positive scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactSeries ContactScalar ContactTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Decay.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Notation W := (@aer_contact_bell R).
Local Notation G := (@aer_contact_scalar R).
Local Notation U := (@aer_contact_scalar_first R).
Local Notation V := (@aer_contact_scalar_second R).

(** Source for [aer_contact_fourth_moment]: blueprint ct:new-periodised.
    Apply the second-degree exponential bound with argument
    u²/2. *)
Lemma aer_contact_fourth_moment (u : R) :
    1 <= `|u| -> u^+2 * (u^+2 * W u) <= 16.
Proof.
move=> hu.
have up : 0 < u^+2.
  by rewrite -[u^+2](ger0_norm (sqr_ge0 _)) normrX
    exprn_gt0 //; exact: lt_le_trans ltr01 hu.
have h := @real_exponential_negative_power_upper R 2 (u^+2/2)
  isT (divr_gt0 up (ltr0n R 2)).
have le := ler_wpM2l (ltW up) (ler_wpM2l (ltW up) h).
apply: le_trans le _.
have eq : u^+2 * (u^+2 * (2%:R/(u^+2/2))^+2) = 16.
  have un : u != 0 by rewrite -normr_gt0; exact: lt_le_trans ltr01 hu.
  by field; rewrite (negbTE un).
by rewrite eq.
Qed.

(** Source for [aer_contact_moments]: blueprint ct:new-periodised.
    The same bound applies to each of the polynomial factors
    which occurs beyond one scale from the centre. *)
Lemma aer_contact_moments (u : R) : 1 <= `|u| ->
    u^+2 * W u <= 16 /\ `|u| * (u^+2 * W u) <= 16 /\
      (u^+2 - 1) * (u^+2 * W u) <= 16.
Proof.
move=> hu.
have h : `|u| <= u^+2.
  rewrite -[u^+2](ger0_norm (sqr_ge0 _)) normrX expr2.
  by have := ler_wpM2r (normr_ge0 u) hu; rewrite mul1r.
have w := mulr_ge0 (sqr_ge0 u) (ltW (real_exponential_positive laws (-(u^+2/2)))).
have major (c : R) : c <= u^+2 -> c * (u^+2 * W u) <= 16.
  move=> le; exact (le_trans (ler_wpM2r w le)
    (@aer_contact_fourth_moment u hu)).
split; first by have := major 1 (le_trans hu h); rewrite mul1r.
split; first exact (major _ h).
by apply: major; rewrite lerBlDr lerDl.
Qed.

Local Lemma ratio (x s : R) : 0 < s -> s <= `|x| -> 1 <= `|x/s|.
Proof.
move=> sp le.
by rewrite normrM normfV (gtr0_norm sp) ler_pdivlMr // mul1r.
Qed.

(** Source for [aer_contact_scalar_decay]: blueprint ct:new-periodised.
    The scale in the bound comes from x² divided by s. *)
Lemma aer_contact_scalar_decay : aer_contact_decay G.
Proof.
move=> d L dp dl.
exists (L*16); split; first by rewrite mulr_gt0 ?ltr0n //; exact: lt_le_trans dp dl.
move=> x s /andP[ds sl] sx.
have sp := lt_le_trans dp ds.
have [h _] := @aer_contact_moments _ (@ratio x s sp sx).
have eq : `|G x s| * x^+2 = s * ((x/s)^+2 * W (x/s)).
  rewrite (gtr0_norm (@aer_contact_scalar_positive R x s sp)) /G.
  by field; rewrite (gt_eqF sp).
rewrite eq.
exact (le_trans (ler_wpM2l (ltW sp) h) (ler_wpM2r (ler0n _ _) sl)).
Qed.

(** Source for [aer_contact_first_decay]: blueprint ct:new-periodised.
    The bound for the first derivative is independent of scale. *)
Lemma aer_contact_first_decay : aer_contact_decay U.
Proof.
move=> d L dp _; exists 16; split; first by rewrite ltr0n.
move=> x s /andP[ds _] sx.
have sp := lt_le_trans dp ds.
have [_ [h _]] := @aer_contact_moments _ (@ratio x s sp sx).
have eq : `|U x s| * x^+2 = `|x/s| * ((x/s)^+2 * W (x/s)).
  rewrite /U normrM (gtr0_norm (@aer_contact_scalar_positive R x s sp))
    [`|_ / s|]normrM normrN normfV (gtr0_norm sp) /G.
  by field; rewrite (gt_eqF sp).
by rewrite eq.
Qed.

(** Source for [aer_contact_second_decay]: blueprint ct:new-periodised.
    The lower scale bound controls the extra reciprocal. *)
Lemma aer_contact_second_decay : aer_contact_decay V.
Proof.
move=> d L dp _.
exists (d^-1*16); split; first by rewrite mulr_gt0 ?invr_gt0 ?ltr0n.
move=> x s /andP[ds _] sx.
have sp := lt_le_trans dp ds.
have hu := @ratio x s sp sx.
have [_ [_ h]] := @aer_contact_moments _ hu.
have sign : 0 <= (x/s)^+2 - 1.
  rewrite subr_ge0 -[(x/s)^+2](ger0_norm (sqr_ge0 _)) normrX.
  rewrite expr2; apply: (le_trans hu).
  by have := ler_wpM2r (normr_ge0 (x/s)) hu; rewrite mul1r.
have eq : `|V x s| * x^+2 =
    s^-1 * (((x/s)^+2 - 1) * ((x/s)^+2 * W (x/s))).
  rewrite /V (ger0_norm (mulr_ge0 (mulr_ge0 sign (sqr_ge0 _))
    (ltW (@aer_contact_scalar_positive R x s sp)))) /G.
  by field; rewrite (gt_eqF sp).
rewrite eq.
have inv : s^-1 <= d^-1 by rewrite lef_pV2.
have ip : 0 <= s^-1 by rewrite invr_ge0 (ltW sp).
exact (le_trans (ler_wpM2l ip h) (ler_wpM2r (ler0n _ _) inv)).
Qed.
End Decay.
