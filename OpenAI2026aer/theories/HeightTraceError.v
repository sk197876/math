(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The trace of the derivative of the height test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import HeightQuotient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightTraceError.
Variable R : realType.

(** Source for [aer_height_trace_error]: blueprint in:frequency,
    after eq:in:heightidentity. The error due to regularisation
    is bounded by a fixed multiple of eps on the support. *)
Lemma aer_height_trace_error (m q t u w j f z K C D r eps : R) :
  0 <= m -> 0 <= q -> 0 <= t -> 0 <= z -> 0 <= K -> 0 <= C ->
  0 <= D -> 0 <= r -> 0 < eps -> z <= r -> z^+2 <= 4*D^+2*q ->
  t <= 4*q -> `|t-q| <= K*z*q -> `|u| <= q -> `|u-w| <= C*r*q ->
  j <= m+m*(C*r) -> `|f| <= 2*r*z -> `|f| <= 2*D*q ->
  let a := t/(q+eps) in
  z^+2*(a*j+(2*u-a*(2*w))/(q+eps))+2*a*f <=
    (m+((m+6)*K+(4 * m+8)*C)*r)*z^+2+2*f+(4*(m+2)*D^+2+4*D)*eps.
Proof.
move=> m0 q0 t0 z0 k0 c0 d0 r0 ep zr zq tq near uq uw bound fr fd /=.
have kz := mulr_ge0 k0 z0.
have [aa ak] := aer_height_quotient t0 q0 kz ep tq near.
have k0' := le_trans (normr_ge0 _) ak.
have first := aer_height_scaling_trace q0 ep aa k0' (mulr_ge0 c0 r0)
                m0 ak uq uw bound.
have error := aer_height_epsilon q0 ep (mulr_ge0 (ler0n R 4) (sqr_ge0 D)) zq.
have second := aer_height_flux_error q0 ep z0 k0 d0 ak fr fd.
have m2 := addr_ge0 m0 (ler0n R 2).
have small := ler_wpM2l m2 error.
have h := ler_wpM2l (mulr_ge0 (sqr_ge0 z) (mulr_ge0 m2 k0)) zr.
apply: (le_trans (lerD (ler_wpM2l (sqr_ge0 z) first) second)).
by nra.
Qed.
End HeightTraceError.
