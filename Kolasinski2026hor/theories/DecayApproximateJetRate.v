(** Kolasiński, Lemma 10.7. Combine the Cauchy estimate of 10.5
    with the decay rate of 10.3 at two consecutive dyadic radii,
    using the weight of the larger radius in 10.16(a). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealPower RealPowerNaturalHausdorff RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayApproximateJetRate.
Variables (R : realType) (k j : nat) (s G C z err : R).
Local Notation factor := ((2:R)^+10).
Local Notation weighted := (G*C*factor^+k.+2).
Local Notation p := (1-j%:R).

Theorem mk2_10_7_adjacent_jet_rate :
  0 < s -> 2*s <= 1 -> (j <= k.+1)%N -> 0 <= G -> 0 <= C ->
  err <= G*real_power s p*z -> z <= C*real_power (factor*s) (k.+2%:R:R) ->
  (2*s)^+j*err <= (weighted * (2:R)^+k.+1)*(2*s)^+k.+2.
Proof.
move=> s0 two_s1 jk G0 C0 err_bound decay.
have two0 : 0 < (2:R) := ltr0n R 2.
have twice0 := mulr_gt0 two0 s0.
have s_two : s <= 2*s by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
have s1 := le_trans s_two two_s1.
have factor0 : 0 < factor := exprn_gt0 _ two0.
have power0 : 0 <= real_power s p := real_power_nonnegative _ _.
have weighted0 : 0 <= weighted := mulr_ge0 (mulr_ge0 G0 C0) (exprn_ge0 _ (ltW factor0)).
have point := le_trans err_bound (@ler_wpM2l R (G*real_power s p) (mulr_ge0 G0 power0) _ _ decay).
apply: le_trans (@ler_wpM2l R ((2*s)^+j) (exprn_ge0 j (ltW twice0)) _ _ point) _.
rewrite (@real_power_natural_exponent R (factor*s) k.+2 (ltW (mulr_gt0 factor0 s0))).
have cancellation : s^+j*real_power s p=s.
  rewrite -(@real_power_natural_exponent R s j (ltW s0))
    -real_power_add_exponents_positive //.
  have exponents : (j%:R:R)+p = 1 by rewrite /p addrC subrK.
  by rewrite exponents (@real_power_one_exponent R s (ltW s0)).
have reweight : (2*s)^+j*(G*real_power s p*(C*(factor*s)^+k.+2)) =
    weighted*((2:R)^+j*(s^+j*real_power s p)*s^+k.+2).
  by rewrite !exprMn /weighted; ring.
have outer : (weighted*(2:R)^+k.+1)*(2*s)^+k.+2 =
    weighted*((2:R)^+k.+1*(2*s)^+k.+2) by ring.
rewrite reweight cancellation outer.
apply: (@ler_wpM2l R weighted weighted0).
have two_power : (2:R)^+j <= (2:R)^+k.+1.
  by apply: ler_weXn2l; rewrite ?ler1n.
have s_pow0 : 0 <= s^+k.+2 := exprn_ge0 _ (ltW s0).
have s_power : s*s^+k.+2 <= (2*s)^+k.+2.
  have scaled := @ler_wpM2r R (s^+k.+2) s_pow0 _ _ s1.
  rewrite mul1r in scaled.
  exact: le_trans scaled (@lerXn2r R k.+2 _ _ (ltW s0) (ltW twice0) s_two).
have factored : (2:R)^+j*s*s^+k.+2 = (2:R)^+j*(s*s^+k.+2) by ring.
rewrite factored.
exact: ler_pM (exprn_ge0 _ (ltW two0)) (mulr_ge0 (ltW s0) s_pow0) two_power s_power.
Qed.

End DecayApproximateJetRate.
