(** OpenAI (2026), Section 5. Radial payment at the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.



Section ExcessInitialPrice.
Variable R : realType.
Variables (C M : R).
Local Notation d := ((8*C)^-1).
Local Notation w := (d/(8*M)).
Hypotheses (c1 : 1 <= C) (m1 : 1 <= M).

(** Source for [aer_excess_initial_factors]: blueprint ex:initialization.
    The parameter in the paired horizontal and vertical
    estimates depends only on the scalar and height bounds. *)
Lemma aer_excess_initial_factors :
    [ /\ 0 < d <= 1/8, 0 < w <= 1/8, C*d = 1/8 & 4*w*M = d/2 ].
Proof.
have cp := lt_le_trans ltr01 c1.
have mp := lt_le_trans ltr01 m1.
have eight : (0:R) < 8 by rewrite ltr0n.
have dp : 0 < d by rewrite invr_gt0; exact (mulr_gt0 eight cp).
have wp : 0 < w := divr_gt0 dp (mulr_gt0 eight mp).
have d1 : d <= 1/8.
  by rewrite mul1r (lef_pV2 (mulr_gt0 eight cp) eight); exact (ler_peMr (ltW eight) c1).
split.
- by rewrite dp d1.
- rewrite wp /= ler_pdivrMr ?mulr_gt0 //.
  rewrite (_ : 1/8*(8*M) = M); first by move: m1; lra.
  by field.
- by field; rewrite (gt_eqF cp).
by field; rewrite (gt_eqF cp) (gt_eqF mp).
Qed.

(** Source for [aer_excess_initial_price]: blueprint ex:initialization.
    If the mass is at least one quarter of I, the tilt
    and the reference charge cannot both be small.
    The radial estimate recovers the part due to tilt. *)
Theorem aer_excess_initial_price (Q I A U D Y H error : R) :
    1 <= Q -> 0 < I -> 0 <= Y -> I/4 <= A ->
    A <= C*(D+Y)+I/8 -> U <= M*I -> error <= d*I/2 ->
    4*w*D <= H+4*w^+2*U+2*w*error ->
    w*d*I <= H+Q*Y.
Proof.
move=> q1 ip yn high scalar cap small radial.
have [/andP[dp d1] /andP[wp w1] cd wm] := aer_excess_initial_factors.
have cp := lt_le_trans ltr01 c1.
have wn := ltW wp.
have dn := ltW dp.
have low : d*I <= D+Y by rewrite -(ler_pM2l cp) mulrA cd; lra.
have step := ler_wpM2l (ltac:(by lra) : 0 <= 4*w) low.
have extra := ler_wpM2r yn (ltac:(by lra) : 4*w <= Q).
have cost : 4*w^+2*U <= w*(d*I)/2.
  apply: (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 4) (sqr_ge0 w)) cap)).
  rewrite (_ : 4*w^+2*(M*I) = w*((4*w*M)*I)); last by ring.
  by rewrite wm; rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have loss := ler_wpM2l (ltac:(by lra) : 0 <= 2*w) small.
have nn := mulr_ge0 (mulr_ge0 wn dn) (ltW ip).
rewrite mulrDr -!mulrA in step.
rewrite -!mulrA in extra cost loss nn radial *.
clear - step extra cost loss radial nn.
lra.
Qed.
End ExcessInitialPrice.
