(** OpenAI (2026), Section 5.3. Powers of the logarithmic level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessMomentRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (T F a g : R) (P : nat).
Local Notation q := (E (g*a/2)).
Local Notation d := (E (-(g*a))).
Local Notation e := ((a^+P)^-1).

(** Source for [aer_excess_moment_allowance]: blueprint
    eq:ex:moment-derivative and eq:ex:rough-height.
    The exponential in the bound for the clipped moment
    uses half of the decay in its coefficient. *)
Theorem aer_excess_moment_allowance :
    0 <= F -> L T <= F/2 -> 1 <= a -> F^+2/2 <= a -> a <= T ->
    0 < g -> 2*P%:R <= g*F ->
    [ /\ 1 <= q, 0 <= e, e <= 1 & d*q <= e ].
Proof.
move=> fn logT a1 low high gp large.
have ap := lt_le_trans ltr01 a1.
have tp := lt_le_trans ap high.
have pos := mulr_gt0 gp ap.
have q1 : 1 <= q.
  rewrite -[leLHS](real_exponential_zero laws) real_exponential_order.
  exact (divr_ge0 (ltW pos) (ler0n R 2)).
have ap0 := exprn_gt0 P ap.
split; first exact q1.
- by rewrite invr_ge0 ltW.
- by rewrite invf_le1 //; exact (exprn_ege1 P a1).
have bound : a^+P <= q.
  apply: (le_trans (lerXn2r P (ltW ap) (ltW tp) high)).
  rewrite -[in leLHS](real_exponential_logarithm laws tp)
    -real_exponential_natural_multiple real_exponential_order.
  have u := ler_wpM2r fn large.
  have v := ler_wpM2l (ltW gp) low.
  have w := ler_wpM2l (ler0n R P) logT.
  rewrite expr2 !mulrA in v; rewrite mulrA in w.
  lra.
have id : d*q = q^-1.
  rewrite -real_exponential_negative_inverse -(real_exponential_add laws).
  by congr (E _); lra.
by rewrite id (lef_pV2 (real_exponential_positive laws _) ap0).
Qed.

(** Source for [aer_excess_moment_tail]: blueprint eq:ex:rough-height.
    A test outside the ball of radius as pays for the
    original mass as well as for the charge. *)
Theorem aer_excess_moment_tail (m : nat) :
    32 <= a -> L (5*2^+m) <= a -> g <= 1 -> d*q <= e ->
    (5*2^+m)*E (-(a^+2/8)) <= e*E (-a).
Proof.
move=> a0 ct g1 low.
have ap := lt_le_trans (ltr0n R 32) a0.
have cp := mulr_gt0 (ltr0n R 5) (exprn_gt0 m (ltr0n R 2)).
apply: (le_trans _ (ler_wpM2r (ltW (real_exponential_positive laws (-a))) low)).
rewrite -[in leLHS](real_exponential_logarithm laws cp)
  -!(real_exponential_add laws) real_exponential_order.
have sq := ler_wpM2r (ltW ap) a0.
have le := ler_piMl (ltW ap) g1.
by rewrite expr2; lra.
Qed.
End ExcessMomentRate.
