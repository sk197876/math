(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Absorb the normal derivative and the mixed term in the reference weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScaledVariation.
Variables (R : realType) (m : nat) (k : R).

(** Source for [aer_variation_bound]: blueprint lt:curvedvariation,
    item:lt:cv:main. Here r is the height, g the norm of the
    horizontal derivative, h the norm of the normal derivative
    of mean curvature and f the length of the test field. *)
Definition aer_variation_bound (r e g h f : R) :=
  4*k*r*e*g+(h*r+2 * m%:R*k^+3*r^+2+6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*r)*f.

(** Source for [aer_variation_constant]: blueprint lt:curvedvariation,
    item:lt:cv:scaled. *)
Definition aer_variation_constant :=
  Num.max (4*k) (1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2).

(** Source for [aer_variation_young]: blueprint lt:curvedvariation,
    final display. *)
Lemma aer_variation_young (r a w : R) :
  a^+2 + r^+2 <= w -> a*r <= 1/2*w.
Proof.
move=> high; have zero := sqr_ge0 (a-r).
rewrite sqrrB in zero; lra.
Qed.

(** Source for [aer_variation_lower_order]: blueprint lt:curvedvariation,
    final display. *)
Lemma aer_variation_lower_order (r e h w : R) :
  0 <= k -> 0 <= e -> r^+2 + h^+2 <= w ->
  h*r+2 * m%:R*k^+3*r^+2+6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*r <=
  (1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2)*(e+w).
Proof.
move=> k0 e0 high.
have r2 : r^+2 <= w by have := sqr_ge0 h; lra.
have we : w <= e+w by rewrite lerDr.
have hh : h^+2 + r^+2 <= e+w by rewrite addrC; exact (le_trans high we).
have root : (Num.sqrt e)^+2 + r^+2 <= e+w by rewrite sqr_sqrtr // lerD2l.
have ih := aer_variation_young hh.
have ie := aer_variation_young root.
have i2 := ler_wpM2l (ltac:(by rewrite !mulr_ge0 ?ler0n ?exprn_ge0) :
  0 <= 2 * m%:R*k^+3) (le_trans r2 we).
have i3 := ler_wpM2l (ltac:(by rewrite !mulr_ge0 ?ler0n ?sqr_ge0 ?sqrtr_ge0) :
  0 <= 6*Num.sqrt (m%:R : R)*k^+2) ie.
rewrite 2!(mulrDl _ _ (e+w)); apply: lerD; first exact (lerD ih i2).
rewrite -(mulrA _ (Num.sqrt e) r).
apply: (le_trans i3); rewrite le_eqVlt; apply/orP; left; apply/eqP; by field.
Qed.
(** Source for [aer_variation_scale]: blueprint lt:curvedvariation,
    item:lt:cv:scaled. Keep the two contributions to the constant
    separate until the last estimate. *)
Theorem aer_variation_scale (r e g h f w l t : R) :
  0 <= k -> 0 <= r -> 0 <= e -> 0 <= g -> 0 <= f ->
  r^+2 + h^+2 <= w -> 0 < l -> r <= t ->
  aer_variation_bound r e g h f <=
    aer_variation_constant * (l+t) * ((e+w) * (g + l^-1*f)).
Proof.
move=> k0 r0 e0 g0 f0 high l0 rt.
pose c := aer_variation_constant.
have ac : 4*k <= c by rewrite /c /aer_variation_constant le_max lexx.
have bc : 1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2 <= c.
  by rewrite /c /aer_variation_constant le_max lexx orbT.
have a0 : 0 <= 4*k by rewrite mulr_ge0 ?ler0n.
have c0 := le_trans a0 ac.
have w0 := le_trans (addr_ge0 (sqr_ge0 _) (sqr_ge0 _)) high.
have v0 := addr_ge0 e0 w0.
have lr : r <= l+t by apply: (le_trans rt); rewrite lerDr ltW.
have tl : l <= l+t by rewrite lerDl (le_trans r0 rt).
have first := ler_pM (mulr_ge0 a0 r0) e0 (ler_pM a0 r0 ac lr)
  (ltac:(by rewrite lerDl) : e <= e+w).
have second := le_trans (aer_variation_lower_order k0 e0 high) (ler_wpM2r v0 bc).
have zero : 0 <= l^-1 by rewrite invr_ge0 ltW.
have later := ler_wpM2r (mulr_ge0 v0 (mulr_ge0 zero f0))
  (ler_wpM2l c0 tl).
rewrite /aer_variation_bound (mulrDr (e+w)) (mulrDr (c*(l+t))) ![c*(l+t)*(_*g)]mulrA.
apply: lerD; first exact (ler_wpM2r g0 first).
apply: (le_trans (ler_wpM2r f0 second)).
apply: (le_trans _ later).
rewrite le_eqVlt; apply/orP; left; apply/eqP; field; by rewrite gt_eqF.
Qed.
End ScaledVariation.
