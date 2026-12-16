(** OpenAI (2026), Lemma 5.2 and Proposition 5.4.
    A power bound on the margin reserved at the contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates ExcessParameters ExcessLargeParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessReserve.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation rate := (@aer_signed_rate R).

(** Source for [aer_excess_reserve_parameters]: blueprint
    ex:new-path and eq:ex:bank. The logarithm of T is
    small relative to F after multiplication by any fixed
    exponent. *)
Theorem aer_excess_reserve_parameters (Q P : nat) H :
    (0 < Q)%N ->
    exists T0 : R, 1 < T0 /\ forall T, T0 <= T ->
    let F := rate Q T in
    [ /\ aer_excess_parameters T F H, L T <= F/2 & P%:R*L T <= F ].
Proof.
move=> qp.
have [r [r1 first]] := @aer_excess_large_parameters R Q H qp.
have pp : 0 < (P.+1%:R:R) by rewrite ltr0n.
have [v [_ next]] := @aer_signed_rate_growth R Q 1 (P.+1%:R)^-1 qp
  ltr01 (ltac:(by rewrite invr_gt0)).
exists (Num.max r v); split; first by apply: (lt_le_trans r1); rewrite le_max lexx.
move=> T; rewrite ge_max=> /andP[rt vt] F.
have [data le] := first _ rt.
have [_ ln _ _ _] := data.
have lo := le_trans (ler0n R 4) ln.
have high := (next _ vt).1.
rewrite (real_power_one_exponent lo) mulrC ler_pdivlMr // in high.
split=> //.
rewrite mulrC; apply: (le_trans _ high).
by apply: (ler_wpM2l lo); rewrite ler_nat.
Qed.

Variables (T F C : R) (P : nat).
Local Notation eta := (E (-(2*F))).

(** Source for [aer_excess_reserve]: blueprint eq:ex:bank
    and eq:ex:reset-algebra. The error in the horizontal
    identity can consume the whole margin. The cost then
    appears multiplied by the moment coefficient. *)
Theorem aer_excess_reserve t a I J W :
    0 < T -> C <= F -> P%:R*L T <= F ->
    0 < a <= T -> I = E (2*t-a) -> W <= C*I ->
    J <= eta/4*(W+E (2*t-T)) -> J <= (a^+P)^-1*I.
Proof.
move=> tp cf low /andP[ap at0] same cap pay.
have pos := real_exponential_positive laws (-(2*F)).
have ip : 0 < I by rewrite same; exact (real_exponential_positive laws _).
have cheap : E (2*t-T) <= I by rewrite same real_exponential_order lerD2l lerN2.
have one := divr_ge0 (ltW pos) (ler0n R 4).
apply: (le_trans (le_trans pay (ler_wpM2l one (lerD cap cheap)))).
have src : C+1 <= E F by have := real_exponential_tangent laws F; lra.
have first : eta/4*(C+1) <= E (-F).
  apply: (le_trans (ler_wpM2l one src)).
  rewrite mulrAC -(real_exponential_add laws).
  have id0 : -(2*F)+F = -F by ring.
  rewrite id0; exact (ler_piMr (ltW (real_exponential_positive laws _))
    (ltac:(by rewrite invf_le1 ?ltr0n ?ler1n) : (4:R)^-1 <= 1)).
have power : a^+P <= E F.
  apply: (le_trans (lerXn2r P (ltW ap) (ltW tp) at0)).
  by rewrite -[in leLHS](real_exponential_logarithm laws tp)
    -real_exponential_natural_multiple real_exponential_order.
have id0 : C*I+I = (C+1)*I by ring.
rewrite id0 mulrA; apply: (ler_wpM2r (ltW ip)).
by apply: (le_trans first); rewrite real_exponential_negative_inverse
  (lef_pV2 (real_exponential_positive laws _) (exprn_gt0 P ap)).
Qed.
End ExcessReserve.
