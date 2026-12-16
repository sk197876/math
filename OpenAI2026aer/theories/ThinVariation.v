(** OpenAI (2026), Lemma 8.1.
    Error in the first variation for the field on the collar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import ScaledVariation HorizontalError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ThinVariation.
Variables (R : realType) (m : nat) (k : R).
Local Notation C := (@aer_horizontal_constant R m k).
Local Notation v := (@aer_variation_bound R m k).

(** Source for [aer_thin_variation_bound]: blueprint in:collar,
    between eq:in:radialfield and eq:in:thinmass. The variable h
    denotes sigma squared and M includes the multiplier norm.
    Use the reference weight to estimate the curvature terms. *)
Lemma aer_thin_variation_bound (z e g b f w r M h phi : R) :
  0 <= k -> 0 <= z -> 0 <= e -> 0 <= b -> 0 <= r <= 1 ->
  0 <= M -> 0 <= h -> 0 <= phi ->
  z^+2+b^+2 <= w -> (0 < phi -> z <= h) ->
  g <= M*phi -> f <= M*h*r*phi ->
  v z e g b f <= (4*k+C)*(M*h*phi)*(e+w).
Proof.
move=> k0 z0 e0 b0 /andP[r0 r1] m0 h0 p0 upper small grad field.
have k4 := mulr_ge0 (ler0n R 4) k0.
have w0 := le_trans (addr_ge0 (sqr_ge0 z) (sqr_ge0 b)) upper.
have q0 := mulr_ge0 (mulr_ge0 m0 h0) p0.
have top : z*phi <= h*phi.
  case: (ltP 0 phi)=> [pos|lo]; first exact (ler_wpM2r p0 (small pos)).
  have -> : phi = 0 by apply/eqP; rewrite eq_le lo p0.
  by rewrite !mulr0.
have lower := @aer_horizontal_lower_order R m k z e b r w r k0 z0 e0 b0
  r0 (lexx _) r1 upper.
have r2 : r^+2 <= 1 by rewrite expr2; exact (le_trans (ler_piMl r0 r1) r1).
have c0 := aer_horizontal_constant_nonnegative m k0.
rewrite /aer_variation_bound (mulrDl (4*k)) mulrDl; apply: lerD.
- apply: (le_trans (ler_wpM2l (mulr_ge0 (mulr_ge0 k4 z0) e0) grad)).
  have a : 4*k*z*e*(M*phi) = 4*k*M*(z*phi)*e by ring.
  have q : 4*k*(M*h*phi) = 4*k*M*(h*phi) by ring.
  rewrite a q.
  exact (ler_pM (mulr_ge0 (mulr_ge0 k4 m0) (mulr_ge0 z0 p0)) e0
    (ler_wpM2l (mulr_ge0 k4 m0) top) (ler_wpDr w0 (lexx _))).
have pos : 0 <= b*z+2 * m%:R*k^+3*z^+2+6*Num.sqrt (m%:R:R)*k^+2*Num.sqrt e*z.
  by rewrite !addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?sqrtr_ge0.
apply: (le_trans (ler_wpM2l pos field)).
have swap (a : R) : a*(M*h*r*phi) = (a*r)*(M*h*phi) by ring.
rewrite swap (mulrAC C (M*h*phi)).
have wide := ler_wpM2l c0 (lerD (ler_piMl e0 r2) (lexx w)).
exact (ler_wpM2r q0 (le_trans lower wide)).
Qed.

End ThinVariation.
