(** OpenAI (2026), Lemma 2.7. Estimate the contribution
    of a one-sided test of prescribed transition width. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section TransitionWidth.
Variable R : realType.

(** Source for [aer_transition_width]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The slack h makes the
    transition smooth also at d equal to zero. *)
Lemma aer_transition_width (T L C r J d h : R) :
  0 <= T -> 0 <= L -> 0 <= C -> 0 <= r -> 0 < J -> 0 < h ->
  r*(T/(J*r*Num.sqrt d + h)*L*C)*Num.sqrt d <= T*L*C/J.
Proof.
move=> tn ln cn rn jp hp.
pose w := J*r*Num.sqrt d + h.
have lo : 0 <= J*r*Num.sqrt d := mulr_ge0 (mulr_ge0 (ltW jp) rn) (sqrtr_ge0 d).
have wp : 0 < w by apply: (lt_le_trans hp); rewrite /w lerDr.
have le : J*r*Num.sqrt d <= w by rewrite /w lerDl (ltW hp).
have bound := ler_wpM2l (mulr_ge0 (mulr_ge0 tn ln) cn) le.
rewrite ler_pdivlMr // -(ler_pM2r wp).
rewrite (_ : r * (T / (J * r * Num.sqrt d + h) * L * C) * Num.sqrt d * J * w =
  T * L * C * (J*r*Num.sqrt d)); first exact bound.
have nz := lt0r_neq0 wp.
by rewrite -/w; field; rewrite (negbTE nz).
Qed.
End TransitionWidth.
