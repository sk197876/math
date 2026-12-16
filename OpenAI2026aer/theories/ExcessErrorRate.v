(** OpenAI (2026), Lemma 5.2. Geometric and tail errors. *)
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

Section ExcessErrorRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables T F : R.
Local Notation eta := (E (-(2*F))).
Local Notation d := (E (-T)).
Hypotheses (tp : 0 < T) (fp : 8 <= F) (logT : L T <= F)
  (small : F^+4 <= T).

(** Source for [aer_excess_error_room]: blueprint eq:ex:bank.
    The exponential margin dominates the polynomial loss
    from differentiation on the ball of radius Ts. *)
Lemma aer_excess_error_room k :
    0 < k -> k^-1 <= F -> 6*F <= k*T.
Proof.
move=> kp high.
have fn : 0 <= F by move: fp; lra.
have one := ler_wpM2l (ltW kp) high.
rewrite mulfV ?gt_eqF // in one.
have sq : 6 <= F^+2 by move: fp; nra.
have up : 6*F <= F^+3.
  by rewrite mulrC exprS; exact (ler_wpM2l fn sq).
apply: (le_trans up).
apply: (le_trans (ler_peMl (exprn_ge0 _ fn) one)).
by rewrite -mulrA -exprS; exact (ler_wpM2l (ltW kp) small).
Qed.

(** Source for [aer_excess_geometric_rate]: blueprint eq:ex:bank. *)
Theorem aer_excess_geometric_rate (k C g : R) :
    0 < k -> k^-1 <= F -> 0 <= C -> 8*C <= F ->
    0 <= g -> g <= E (-(k*T)) ->
    C*g*(1+T^+2) <= eta/4.
Proof.
move=> kp high cn low gn scale.
have room := aer_excess_error_room kp high.
have t1 : 1 <= T.
  have q : 1 <= F by move: fp; lra.
  exact (le_trans (exprn_ege1 4 q) small).
have cap : 1+T^+2 <= 2*T^+2 by have := exprn_ege1 2 t1; lra.
rewrite ler_pdivlMr ?ltr0n //.
have eqn : C*g*(1+T^+2)*4 <= 8*C*g*T^+2.
  have le := ler_wpM2l (mulr_ge0 cn gn) cap.
  by nra.
apply: (le_trans eqn).
have paid : 8*C <= E F by have := real_exponential_tangent laws F; lra.
have product := ler_pM (mulr_ge0 (ler0n R 8) cn) gn paid scale.
apply: (le_trans (ler_wpM2r (sqr_ge0 T) product)).
have t2 : T^+2 = E (2*L T).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
rewrite t2 -!(real_exponential_add laws) real_exponential_order.
by move: logT; lra.
Qed.

(** Source for [aer_excess_edge_rate]: blueprint eq:ex:bank.
    Only the Gaussian at twice the current radius is used
    in the error term, so the estimate also applies at
    the lower endpoint of the strip. *)
Theorem aer_excess_edge_rate (m : nat) (C : R) :
    4*C*(5*2^+m) <= F ->
    C*((5*2^+m)*E (-(T^+2/8))) <= eta/4*d.
Proof.
move=> low.
have fn : 1 <= F by move: fp; lra.
have room : F <= T by have := ler_weXn2l fn (ltac:(by []) : (1 <= 4)%N);
  rewrite expr1; exact (fun h => le_trans h small).
have big : 32 <= T.
  have sq : 32 <= F^+2 by move: fp; nra.
  exact (le_trans sq (le_trans (ler_weXn2l fn (ltac:(by []) : (2 <= 4)%N)) small)).
have decay : T+3*F <= T^+2/8.
  by have up := ler_wpM2r (ltW tp) big; nra.
have paid : 4*C*(5*2^+m) <= E F by have := real_exponential_tangent laws F; lra.
rewrite -(ler_pM2l (ltac:(by rewrite ltr0n) : (0:R) < 4)).
have left : 4*(C*((5*2^+m)*E (-(T^+2/8)))) =
    4*C*(5*2^+m)*E (-(T^+2/8)) by ring.
have right : 4*(eta/4*d) = eta*d by field.
rewrite left right.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) paid)).
by rewrite -!(real_exponential_add laws) real_exponential_order; lra.
Qed.
End ExcessErrorRate.
