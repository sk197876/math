(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The denominator of the regularised radial field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightQuotient.
Variable R : realType.

(** Source for [aer_height_quotient]: blueprint in:frequency,
    after eq:in:heightidentity. Here t is the squared radius,
    q the squared length of its half gradient and eps the
    regularising constant. *)
Lemma aer_height_quotient (t q K eps : R) :
  0 <= t -> 0 <= q -> 0 <= K -> 0 < eps -> t <= 4*q -> `|t-q| <= K*q ->
  0 <= t/(q+eps) <= 4 /\ `|t/(q+eps)-1| <= K + eps/(q+eps).
Proof.
move=> t0 q0 k0 ep high bound.
have den : 0 < q+eps by lra.
have step : q <= q+eps by rewrite lerDl ltW.
split.
- by rewrite (divr_ge0 t0 (ltW den)) /= ler_pdivrMr //; lra.
have iden : t/(q+eps)-1 = (t-q-eps)/(q+eps).
  by rewrite -addrA -opprD mulrBl divff ?gt_eqF.
rewrite iden normrM normfV (ger0_norm (ltW den)) ler_pdivrMr // mulrDl divfK ?gt_eqF //.
apply: (le_trans (ler_normB _ _)).
by rewrite (ger0_norm (ltW ep)) lerD2r; exact: (le_trans bound (ler_wpM2l k0 step)).
Qed.

(** Source for [aer_height_quotient_trace]: blueprint in:frequency,
    after eq:in:heightidentity. The derivative of the quotient
    contributes the second summand of the trace. *)
Lemma aer_height_quotient_trace (u v q eps a K D : R) :
  0 <= q -> 0 < eps -> 0 <= a <= 4 -> 0 <= K -> 0 <= D ->
  `|a-1| <= K -> `|u| <= q -> `|u-v| <= D*q ->
  (2*u-a*(2*v))/(q+eps) <= 2*K + 8*D.
Proof.
move=> q0 ep /andP[a0 a4] k0 d0 ak uq uv.
have den : 0 < q+eps by lra.
have larger : q <= q+eps by lra.
have step : `|(a-1)*u| <= K*q.
  rewrite normrM; exact: (ler_pM (normr_ge0 _) (normr_ge0 _) ak uq).
have next : `|a*(u-v)| <= 4*(D*q).
  rewrite normrM (ger0_norm a0); exact: (ler_pM a0 (normr_ge0 _) a4 uv).
have iden : 2*u-a*(2*v) = 2*(a*(u-v)-(a-1)*u) by ring.
rewrite ler_pdivrMr // iden.
apply: (le_trans (ler_wpM2l (ler0n R 2) (le_trans (ler_norm _) (ler_normB _ _)))).
apply: (le_trans (ler_wpM2l (ler0n R 2) (lerD next step))).
have sign : 0 <= 2*K+8*D by lra.
apply: (le_trans _ (ler_wpM2l sign larger)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_height_scaling_trace]: blueprint in:frequency,
    after eq:in:heightidentity. Bound the principal part of the
    trace and the derivative of the quotient together. *)
Lemma aer_height_scaling_trace (u v q eps a K D m j : R) :
  0 <= q -> 0 < eps -> 0 <= a <= 4 -> 0 <= K -> 0 <= D -> 0 <= m ->
  `|a-1| <= K -> `|u| <= q -> `|u-v| <= D*q -> j <= m+m*D ->
  a*j+(2*u-a*(2*v))/(q+eps) <= m+(m+2)*(K+4*D).
Proof.
move=> q0 ep aa k0 d0 m0 ak uq uv upper.
have h := aer_height_quotient_trace q0 ep aa k0 d0 ak uq uv.
have /andP[a0 a4] := aa.
have left := ler_wpM2l a0 upper.
have right := ler_wpM2r (mulr_ge0 m0 d0) a4.
have near := ler_wpM2r m0 (le_trans (ler_norm _) ak).
apply: (le_trans (lerD left h)).
by nra.
Qed.

(** Source for [aer_height_epsilon]: blueprint in:frequency,
    cutoff argument following eq:in:heightidentity. *)
Lemma aer_height_epsilon (q eps z C : R) :
  0 <= q -> 0 < eps -> 0 <= C -> z <= C*q ->
  eps/(q+eps)*z <= C*eps.
Proof.
move=> q0 ep c0 high.
have den : 0 < q+eps by lra.
rewrite mulrAC ler_pdivrMr //.
have bound := ler_wpM2l (ltW ep) high.
have sign := mulr_ge0 c0 (sqr_ge0 eps).
by rewrite expr2 in sign; nra.
Qed.

(** Source for [aer_height_flux_error]: blueprint in:frequency,
    after eq:in:heightidentity. Use the other factor of the
    displacement to estimate the error in the normal flux. *)
Lemma aer_height_flux_error (q eps a z r K D f : R) :
  0 <= q -> 0 < eps -> 0 <= z -> 0 <= K -> 0 <= D ->
  `|a-1| <= K*z+eps/(q+eps) -> `|f| <= 2*r*z -> `|f| <= 2*D*q ->
  2*a*f <= 2*f+4*K*r*z^+2+4*D*eps.
Proof.
move=> q0 ep z0 k0 d0 ak fr fd.
have den : 0 < q+eps by lra.
have step := ler_wpM2r (normr_ge0 f) ak.
rewrite -normrM mulrDl in step.
rewrite [X in _ <= X]mulrDl in step.
have main := ler_wpM2l (mulr_ge0 k0 z0) fr.
have last := aer_height_epsilon q0 ep (mulr_ge0 (ler0n R 2) d0) fd.
have le := le_trans (ler_norm _) (le_trans step (lerD main last)).
by rewrite expr2; nra.
Qed.
End HeightQuotient.
