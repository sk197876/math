(** OpenAI (2026), Proposition 8.3, blueprint in:new-variables and
    in:bootstrap. After increasing the lower bound for s = -log r,
    all the errors used in the moderate range have a common bound
    which is integrable in s. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InwardErrors.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_exponential_tail]: blueprint in:new-variables,
    eq:in:exponentialerror. A single term of the exponential estimate
    suffices for each of the powers used below. *)
Lemma aer_exponential_tail (k : nat) (M c : R) :
  0 <= M -> 0 < c -> exists b : R, 1 <= b /\
    forall x, b <= x -> M * (E (-(c*x)) * x^+k) <= 1.
Proof.
move=> M0 c0.
pose a := (k.+1%:R : R)/c.
exists (Num.max 1 (M*a^+k.+1)); split; first by rewrite le_max lexx.
move=> x; rewrite ge_max=> /andP[x1 bound].
have x0 := lt_le_trans ltr01 x1.
have high := @real_exponential_negative_power_upper R k.+1 (c*x)
  (ltn0Sn k) (mulr_gt0 c0 x0).
have rise := ler_wpM2r (ltW (exprn_gt0 k x0)) high.
apply: le_trans (ler_wpM2l M0 rise) _.
have div : k.+1%:R/(c*x) = a/x by rewrite /a invfM mulrA.
have xk : x^+k != 0 by rewrite gt_eqF // exprn_gt0.
have cancel : (x^-1)^+k.+1 * x^+k = x^-1.
  by rewrite exprS exprVn -mulrA mulVf // mulr1.
by rewrite div exprMn -[(_*_) * x^+k]mulrA cancel mulrA ler_pdivrMr // mul1r.
Qed.

(** Source for [aer_inward_error]: blueprint in:bootstrap.
    The factor 8192 permits the bound of [aer_moderate_frequency_derivative]
    and the derivative of the factor 1 + 1/s. *)
Definition aer_inward_error (s : R) := (s^-1)^+2 / 8192.

(** Source for [aer_inward_error_bound]: blueprint in:bootstrap.
    The error is positive throughout the range of inward times. *)
Lemma aer_inward_error_bound (s : R) :
  1 <= s -> 0 < aer_inward_error s <= 1/100.
Proof.
move=> s1.
have s0 := lt_le_trans ltr01 s1.
have inv : 0 < s^-1 <= 1 by rewrite invr_gt0 s0 invf_le1.
have bound := lerXn2r 2 (ltW (andP inv).1) ler01 (andP inv).2.
rewrite expr1n in bound.
rewrite /aer_inward_error; apply/andP; split.
- by rewrite divr_gt0 // exprn_gt0 // invr_gt0.
lra.
Qed.

(** Source for [aer_inverse_square_bound]: blueprint in:bootstrap.
    Replace T by the smaller s only in the denominator of the bound. *)
Lemma aer_inverse_square_bound (s T x : R) :
  0 < s -> s <= T -> 0 <= x -> 8192*(x*T^+2) <= 1 -> x <= aer_inward_error s.
Proof.
move=> s0 st x0 bound.
have compare := lerXn2r 2 (ltW s0) (le_trans (ltW s0) st) st.
have small := ler_wpM2l x0 compare.
rewrite /aer_inward_error exprVn ler_pdivlMr //.
rewrite -[leRHS]mul1r ler_pdivlMr ?exprn_gt0 //.
rewrite [x*8192]mulrC -mulrA.
by apply: le_trans _ bound; rewrite ler_wpM2l ?ler0n.
Qed.

(** Source for [aer_scale_errors]: blueprint in:new-variables,
    eq:in:exponentialerror. The last two bounds are uniform on the
    whole interval 1 ≤ P ≤ T to the fourth power. *)
Record aer_scale_errors (C s T eta : R) : Prop := {
  aer_scale_time : 1 <= s;
  aer_scale_logarithm : s <= T;
  aer_scale_coefficient : 0 <= eta;
  aer_scale_radius : C * E (-s) <= aer_inward_error s;
  aer_scale_g : C * (T^+20)^-1 * T^+4 <= aer_inward_error s;
  aer_scale_eta : eta * (1+T^+4) * T^+4 <= aer_inward_error s
}.

(** Source for [aer_late_scale_errors]: blueprint in:bootstrap.
    Choose the time after fixing C and the exponential decay constant c.
    The parameter B allows a further reduction of the radius after
    the bound on P is known. *)
Theorem aer_late_scale_errors (C c B : R) :
  1 <= C -> 0 < c -> 0 <= B ->
  exists a, 1 <= a /\ forall s T eta, a <= s -> s <= T ->
    0 <= eta <= C * E (-(c*T)) ->
    aer_scale_errors C s T eta /\ eta*(1+B) <= 1/8.
Proof.
move=> C1 c0 B0.
have C0 := le_trans ler01 C1.
have B1 : 0 <= 1+B by lra.
have first := @aer_exponential_tail 2 (8192*C) 1 (ltac:(by rewrite mulr_ge0 ?ler0n)) ltr01.
have second := @aer_exponential_tail 10 (8192*2*C) c (ltac:(by rewrite !mulr_ge0 ?ler0n)) c0.
have third := @aer_exponential_tail 0 (8*(1+B)*C) c (ltac:(by rewrite !mulr_ge0 ?ler0n)) c0.
move: first second third=> [a [a1 radius]] [b [_ high]] [d [_ after]].
exists (Num.max a (Num.max (8192*C) (Num.max b d))); split.
- by rewrite !le_max a1.
move=> s T eta; rewrite !ge_max=> /andP[as_ /andP[Cs /andP[bs ds]]] st /andP[e0 e_small].
have s1 := le_trans a1 as_.
have s0 := lt_le_trans ltr01 s1.
have T1 := le_trans s1 st.
have T0 := lt_le_trans ltr01 T1.
split; last first.
- have tail := after T (le_trans ds st); rewrite expr0 mulr1 in tail.
  clear -tail B1 e_small; have := ler_wpM2r B1 e_small; lra.
constructor=> //.
- have tail := radius s as_; rewrite mul1r in tail.
  apply: (aer_inverse_square_bound s0 (lexx _)).
  + exact: (mulr_ge0 C0 (ltW (real_exponential_positive laws _))).
  by rewrite !mulrA in tail *.
- have g0 : 0 <= C*(T^+20)^-1*T^+4.
    by rewrite !mulr_ge0 ?invr_ge0 ?exprn_ge0 //; exact: ltW.
  apply: (aer_inverse_square_bound s0 st g0).
  have enough : 8192*C <= T^+14.
    apply: le_trans (le_trans Cs st) _.
    by have := ler_wpM2l (ltW T0) (exprn_ege1 13 T1); rewrite mulr1 -exprS.
  have big := ler_wpM2r (ltW (exprn_gt0 6 T0)) enough.
  rewrite -exprD in big.
  have rearrange : 8192*(C*(T^+20)^-1*T^+4*T^+2) = 8192*C*T^+6/T^+20.
    by rewrite (exprD T 4 2); ring.
  by rewrite rearrange ler_pdivrMr ?exprn_gt0 // mul1r.
have T4 := exprn_ege1 4 T1.
have body : 0 <= eta*(1+T^+4)*T^+4 by rewrite !mulr_ge0 ?addr_ge0 ?exprn_ge0 //; exact: ltW.
apply: (aer_inverse_square_bound s0 st body).
have simple : 1+T^+4 <= 2*T^+4 by clear -T4; lra.
have compare := ler_wpM2r (ltW (exprn_gt0 4 T0)) (ler_wpM2l e0 simple).
have tail := high T (le_trans bs st).
have absorbed := ler_wpM2r (ltW (exprn_gt0 10 T0)) e_small.
have power : T^+4*T^+4*T^+2 = T^+10 by rewrite -!exprD.
have bound := ler_wpM2r (sqr_ge0 T) compare.
have rearrange : eta*(2*T^+4)*T^+4*T^+2 = 2*(eta*T^+10).
  by rewrite -power; ring.
rewrite rearrange in bound.
clear -bound absorbed tail; lra.
Qed.
End InwardErrors.
