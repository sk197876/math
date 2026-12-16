(** OpenAI (2026), Lemmas 5.1 and 5.2.
    The strict starting inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates ExcessParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessStartRates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables T F : R.
Local Notation eta := (E (-(2*F))).
Local Notation rho := (@aer_excess_roof R T F).
Local Notation delta := (E (-(F^+2))).
Local Notation d := (E (-T)).

(** Source for [aer_excess_threshold_loss]: blueprint
    ex:new-path and eq:ex:bottom-density. The small
    coefficient of the area error is below the margin. *)
Lemma aer_excess_threshold_loss (K : R) :
    4 <= F -> K <= F -> K*delta <= eta.
Proof.
move=> high low.
have bound : K <= E F by have := real_exponential_tangent laws F; lra.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) bound)).
by rewrite -(real_exponential_add laws) real_exponential_order; nra.
Qed.

(** Source for [aer_excess_reserved_mass]: blueprint ex:new-path.
    The contradiction hypothesis supplies more than the
    mass needed both for localisation and for a hit. *)
Lemma aer_excess_reserved_mass (K : R) :
    K <= F -> K*eta*d < E (-F)*d.
Proof.
move=> low.
have hi : K < E F by have := real_exponential_tangent laws F; lra.
rewrite (ltr_pM2r (real_exponential_positive laws _)).
have above : K*eta < E F*eta by rewrite (ltr_pM2r (real_exponential_positive laws _)).
apply: (lt_le_trans above).
by rewrite -(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_excess_initial_room]: blueprint
    eq:ex:threshold-control and eq:ex:future. A dilation
    by a factor at most the exponential of F is harmless. *)
Lemma aer_excess_initial_room (m : nat) :
    4 <= F -> 16*(m%:R+1) <= F -> F^+4 <= T ->
    -10*F <= L rho ->
    [ /\ F <= T/8, (m%:R+1)*(F-L rho) <= T/8 &
      F^+2 < T/2 ].
Proof.
move=> fp big up r.
have mn := ler0n R m.
have sq : 16*F^+2 <= T.
  have le : 16 <= F^+2 by nra.
  have hi := ler_wpM2r (sqr_ge0 F) le.
  rewrite -exprD in hi; exact (le_trans hi up).
have le := ler_wpM2r (ltac:(by lra) : 0 <= F) big.
have room := ler_wpM2l (ltac:(by lra) : 0 <= m%:R+1) r.
have pos := mulr_ge0 mn (ltac:(by lra) : 0 <= F).
by split; nra.
Qed.

(** Source for [aer_excess_strict_top]: blueprint
    eq:ex:threshold-control. The full charge suffices
    for this estimate, uniformly in the centre. *)
Theorem aer_excess_strict_top (m : nat) (N : R) :
    4 <= F -> 16*(m%:R+1) <= F -> F^+4 <= T ->
    -10*F <= L rho -> N <= F ->
    (rho^+m)^-1*N*d < delta.
Proof.
move=> fp big up rr low.
have [h space small] := @aer_excess_initial_room m fp big up rr.
have rn := real_exponential_positive laws (-(8*F+2*L T)).
have pn : 0 < (rho^+m)^-1 by rewrite invr_gt0 exprn_gt0.
have hi : N < E F by have := real_exponential_tangent laws F; lra.
have step : (rho^+m)^-1*N < (rho^+m)^-1*E F by rewrite ltr_pM2l.
have above : (rho^+m)^-1*N*d < (rho^+m)^-1*E F*d.
  by rewrite (ltr_pM2r (real_exponential_positive laws _)).
apply: (lt_le_trans above).
have exact0 : rho^+m = E (m%:R * L rho).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws rn).
rewrite exact0 -real_exponential_negative_inverse -!(real_exponential_add laws)
  real_exponential_order.
have mn := ler0n R m.
have le := ler_wpM2r (ltac:(by lra) : 0 <= F) big.
have room := ler_wpM2l mn rr.
by nra.
Qed.
End ExcessStartRates.
