(** Kolasiński, Lemma 10.7. Undo the normalisation of beta
    and square the decay bound to obtain the height
    hypothesis used in Lemma 10.16(a). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import RealPower RealPowerHalfNatural.
From MK2 Require Import DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayApproximateHeightRate.
Variables (R : realType) (m k : nat) (s L Gamma w t : R).

Theorem mk2_10_7_dyadic_height_rate :
  0 < s <= 1 -> 0 <= L -> 0 <= Gamma -> 0 <= w ->
  (@mk2_9_8_normalised_excess R s m.+2 w%:E <= (Gamma*s^+k.+2)%:E)%E ->
  t <= (1+L)^+2*w -> t <= ((1+L)*Gamma)^+2*s^+(m+2*k.+1).
Proof.
move=> /andP[s0 s1] L0 Gamma0 w0 beta upper.
have w_range : (0 <= w%:E < +oo)%E by rewrite lee_fin w0 ltry.
have [e0 [normalised value]] := @mk2_9_8_normalised_excess_square R s m.+2 w%:E s0 w_range.
pose e := fine (@mk2_9_8_normalised_excess R s m.+2 w%:E).
have cap : e <= Gamma*s^+k.+2 by move: beta; rewrite normalised lee_fin.
have power0 j : 0 <= s^+j := exprn_ge0 j (ltW s0).
have sq := @lerXn2r R 2 _ _ e0 (mulr_ge0 Gamma0 (power0 _)) cap.
have h := EFin_inj value.
have rpow : (real_power s (m.+2%:R/2))^+2 = s^+m.+2.
  by rewrite (@real_power_half_natural R s m.+2 s0) -exprM [(m.+2*2)%N]mulnC exprM sqr_sqrtr ?ltW.
have integral_bound : w <= Gamma^+2*s^+(m.+2+2*k.+2).
  rewrite h exprMn rpow.
  have compare := @ler_wpM2l R (s^+m.+2) (power0 _) _ _ sq.
  have factor : s^+m.+2*(Gamma*s^+k.+2)^+2 = Gamma^+2*s^+(m.+2+2*k.+2).
    by rewrite (exprD s m.+2 (2*k.+2)) (mulnC 2 k.+2) (exprM s k.+2 2) exprMn; ring.
  by rewrite factor in compare.
have exponent : (m+2*k.+1 <= m.+2+2*k.+2)%N.
  apply: leq_add; first exact: leq_trans (leqnSn m) (leqnSn m.+1).
  exact: leq_mul (leqnn 2) (leqnSn k.+1).
have final_power := @ler_wiXn2l R s (ltW s0) s1 _ _ exponent.
have improve := @ler_wpM2l R (Gamma^+2) (sqr_ge0 Gamma) _ _ final_power.
apply: le_trans upper _.
have factor : ((1+L)*Gamma)^+2*s^+(m+2*k.+1) = ((1+L)^+2)*(Gamma^+2*s^+(m+2*k.+1)).
  by rewrite exprMn -mulrA.
rewrite factor.
exact: (@ler_wpM2l R ((1+L)^+2) (sqr_ge0 _) _ _ (le_trans integral_bound improve)).
Qed.

End DecayApproximateHeightRate.
