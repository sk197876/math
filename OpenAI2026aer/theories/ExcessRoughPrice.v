(** OpenAI (2026), Section 5.4. The contributions to the rough height bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted ExcessRoughCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessRoughPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation adj := (@aer_excess_adjusted R).
Variables (T F a g beta C C1 B h q : R).
Local Notation d := (E (-adj a)).
Local Notation z := (E (-(g*a))).
Local Notation J s := (s^+2*E (-a)).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (fp : 256 <= F)
  (low : F^+2 <= a) (high : a <= T)
  (gp : 0 < g) (g1 : 4*g <= 1) (gb : 4*g <= beta) (big : 20 <= g*F)
  (cn : 0 <= C1) (hn : 0 <= h) (qn : 0 <= q)
  (prices : 2* `|B|+h+8*C1+320*q <= C) (cf : 4*C <= F).

(** Source for [aer_excess_rough_price]: blueprint eq:ex:rough-height
    and ex:initialization. The second alternative includes
    a single merged group at the threshold. *)
Theorem aer_excess_rough_price (A : R) :
    (exists p, p <= T /\ A = p*h) \/
    (exists r, 0 <= r <= T^+6 /\ A = q*(10*(32*(a^+9*r)))) ->
    forall s s1 w, 0 < s -> s/2 <= s1 ->
    w <= B*(2*a*s)*pow d beta+(A+8*C1*a^+9)*Num.sqrt (J s) ->
    w <= z*s1.
Proof.
move=> cases s s1 w sp short sum0.
have [first _ _ _ _] := @aer_excess_adjusted_room R T F a tp logT fp low high.
have one : 1 <= a by move: fp; lra.
have t1 := le_trans one high.
have an := le_trans ler01 one.
have scale : T <= T^+16.
  by rewrite -[leLHS]expr1; exact (ler_weXn2l t1 (isT : (1 <= 16)%N)).
have power := lerXn2r 9 an (ltW tp) high.
have np := normr_ge0 B.
have nn : 0 <= C by move: prices hn cn qn; lra.
have large : 2*B*a <= C*T^+16.
  apply: (le_trans (ler_wpM2r an (ltac:(by have := ler_norm B; move: prices hn cn qn; lra)
    : 2*B <= C))).
  exact (ler_wpM2l nn (le_trans high scale)).
have fee : A <= (h+320*q)*T^+16.
  case: cases=> [[p [pt ->]]|[r [/andP[rn rt] ->]]].
  - rewrite mulrC; apply: (le_trans (ler_wpM2l hn (le_trans pt scale))).
    by apply: ler_wpM2r; [exact (exprn_ge0 _ (ltW tp))|move: qn; lra].
  have paid := le_trans (ler_wpM2r rn power) (ler_wpM2l (exprn_ge0 _ (ltW tp)) rt).
  rewrite -exprD in paid.
  have price := le_trans paid (ler_weXn2l t1 (isT : (15 <= 16)%N)).
  have eqn : q*(10*(32*(a^+9*r))) = 320*q*(a^+9*r) by ring.
  rewrite eqn.
  apply: (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 320) qn) price)).
  by apply: ler_wpM2r; [exact (exprn_ge0 _ (ltW tp))|move: hn; lra].
have price : A+8*C1*a^+9 <= C*T^+16.
  have sub := le_trans power (ler_weXn2l t1 (isT : (9 <= 16)%N)).
  apply: (le_trans (lerD fee (ler_wpM2l (mulr_ge0 (ler0n R 8) cn) sub))).
  rewrite -mulrDl.
  by apply: ler_wpM2r; [exact (exprn_ge0 _ (ltW tp))|move: prices; lra].
apply: (@aer_excess_rough_height R T F a g beta tp logT fp low high gp g1 gb big
  C s s1 (2*B*a) _ w nn cf sp short large price).
by rewrite [2*B]mulrC -!mulrA; rewrite -!mulrA in sum0.
Qed.
End ExcessRoughPrice.
