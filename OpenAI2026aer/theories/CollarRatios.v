(** OpenAI (2026), Lemmas 8.1 and 8.2, blueprint in:collar
    and in:frequency. Division by the height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import FrequencyBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarRatios.
Variable R : realType.

(** Source for [aer_collar_ratios]: blueprint in:collar,
    eq:in:collarestimates with multiplier one. Keep the
    coefficient of the energy in the second inequality. *)
Lemma aer_collar_ratios (A E R0 H r g c C e eta : R) :
  0 < H -> 0 <= E -> 0 <= R0 -> 0 <= g -> c <= C -> e <= eta ->
  `|A| <= c*(E+r^+2*H)+e*R0 ->
  2*A <= E+c*g*(E+H)+c*r^+2*H+e*R0 ->
  `|A/H| <= C*(E/H+r^+2)+eta*(R0/H) /\
  2*(A/H) <= E/H+C*g*(E/H+1)+C*r^+2+eta*(R0/H).
Proof.
move=> h0 e0 u0 g0 cc ee mag signed.
have hr := mulr_ge0 (sqr_ge0 r) (ltW h0).
have last := ler_wpM2r u0 ee.
have hn := lt0r_neq0 h0.
split.
- rewrite normrM normfV (ger0_norm (ltW h0)) ler_pdivrMr //.
  apply: (le_trans mag (le_trans (lerD (ler_wpM2r (addr_ge0 e0 hr) cc) last) _)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; exact hn.
rewrite mulrA ler_pdivrMr //.
have first := ler_wpM2r (addr_ge0 e0 (ltW h0)) (ler_wpM2r g0 cc).
have second := ler_wpM2r (ltW h0) (ler_wpM2r (sqr_ge0 r) cc).
apply: (le_trans signed (le_trans (lerD (lerD (lerD (lexx E) first) second) last) _)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; exact hn.
Qed.

(** Source for [aer_frequency_ratios]: blueprint in:frequency,
    eq:in:normalfrequency to eq:in:heightfrequency, and in:collar,
    eq:in:collarestimates. Use one constant and one error function
    for the five inequalities. *)
Theorem aer_frequency_ratios (m A E R0 H dA dH r g c C e eta W eps : R) :
  0 < H -> 0 <= E -> 0 <= R0 -> 0 <= g -> c <= C -> e <= eta ->
  W <= C -> eps <= eta ->
  `|A| <= c*(E+r^+2*H)+e*R0 ->
  2*A <= E+c*g*(E+H)+c*r^+2*H+e*R0 ->
  E/H <= Num.sqrt (R0/H)+W*r^+2+eps*(E/H) ->
  `|dA/H-(2*(A/H)-E/H+R0/H)| <=
    C*(r*Num.sqrt (R0/H)+r^+2*(1+E/H))+eta*(E/H+R0/H) ->
  -m <= dH/H <= 2*(E/H)+C*r+eta*(E/H+R0/H) ->
  aer_frequency_estimates m C r g eta (A/H) (E/H) (Num.sqrt (R0/H)) (dA/H) (dH/H).
Proof.
move=> h0 e0 u0 g0 cc ee wc ep mag signed normal hor /andP[lo hi].
have [first second] := aer_collar_ratios h0 e0 u0 g0 cc ee mag signed.
have n0 := divr_ge0 e0 (ltW h0).
have sq := sqr_sqrtr (divr_ge0 u0 (ltW h0)).
split; [exact n0|exact: sqrtr_ge0|by rewrite sq|by rewrite sq| |by rewrite sq|exact lo|by rewrite sq].
apply: (le_trans normal).
exact: (lerD (lerD (lexx _) (ler_wpM2r (sqr_ge0 r) wc)) (ler_wpM2r n0 ep)).
Qed.
End CollarRatios.
