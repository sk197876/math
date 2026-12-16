(** OpenAI (2026), Section 5. Initial comparison of the moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import ExcessBarrier ExcessInitialPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.



Section ExcessInitialComparison.
Variable R : realType.
Variables (C M L : R).
Local Notation d := ((8*C)^-1).
Local Notation w := (d/(8*M)).
Local Notation h := ((8*L)^-1).
Local Notation F := (@aer_excess_barrier R).
Local Notation B := (@aer_excess_inverse_coefficient R).

(** Source for [aer_excess_initial_allowance]: blueprint ex:initialization.
    The price covers the moment bound and the inverse
    of the gap recovered on the preceding interval. *)
Definition aer_excess_initial_allowance := 8*L*(8*M)*(8*C)^+2*M.

(** Source for [aer_excess_initial_payment]: blueprint ex:initialization.
    The log interval has length h. Its contribution is a
    fixed multiple of the reference value I. *)
Lemma aer_excess_initial_payment I :
    1 <= C -> 1 <= M -> 1 <= L -> 0 <= I ->
    [ /\ 0 < h <= 1, (2*L*I)*h <= I/4,
      (w*d*I)*h <= I/2 &
      aer_excess_initial_allowance*((w*d*I)*h) = M*I ].
Proof.
move=> c1 m1 l1 ip.
have cp := lt_le_trans ltr01 c1.
have mp := lt_le_trans ltr01 m1.
have lp := lt_le_trans ltr01 l1.
have [/andP[dp d1] /andP[wp w1] _ _] := @aer_excess_initial_factors R C M c1 m1.
have hp : 0 < h by rewrite invr_gt0 mulr_gt0 ?ltr0n.
have h1 : h <= 1 by rewrite invf_le1 ?mulr_gt0 ?ltr0n //; lra.
split; first by rewrite hp h1.
- by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; rewrite gt_eqF.
- have le := ler_piMr (mulr_ge0 (mulr_ge0 (ltW wp) (ltW dp)) ip) h1.
  apply: (le_trans le).
  have small := ler_piMr (ltW wp) (ltac:(by lra) : d <= 1).
  by rewrite mulrC; apply: (ler_wpM2l ip); lra.
by rewrite /aer_excess_initial_allowance; field; rewrite (gt_eqF cp) (gt_eqF mp) (gt_eqF lp).
Qed.

(** Source for [aer_excess_initial_single]: blueprint ex:initialization.
    Use the recovered gap even if the whole list was
    replaced by one well at the threshold. *)
Theorem aer_excess_initial_single (I Z U a b : R) :
    1 <= C -> 1 <= M -> 1 <= L -> 0 <= I ->
    1 <= a -> 0 <= Z <= I -> U <= M*I ->
    1+aer_excess_initial_allowance <= b ->
    w*d*I*h <= I-Z -> 0 <= F false b a I Z U.
Proof.
move=> c1 m1 l1 ip a1 /andP[zn zi] bound cost gap.
have [_ _ _ eqn] := aer_excess_initial_payment c1 m1 l1 ip.
have ap := lt_le_trans ltr01 a1.
have small : a^-1 <= 1 by rewrite invf_le1.
have left : 0 <= aer_excess_initial_allowance.
  rewrite /aer_excess_initial_allowance.
  have mn := le_trans ler01 m1.
  have ln := le_trans ler01 l1.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 8) ln)
    (mulr_ge0 (ler0n R 8) mn)) (sqr_ge0 _)) mn).
have step := ler_wpM2l left gap.
rewrite eqn in step.
have dn : 0 <= I-Z by rewrite subr_ge0.
have up := ler_wpM2r dn (ltac:(by rewrite /aer_excess_inverse_coefficient; lra) : aer_excess_initial_allowance <= B b a).
have off : (-2-(a^+2)^-1)*Z <= 0.
  have qn : 0 <= (a^+2)^-1 by rewrite invr_ge0 sqr_ge0.
  by apply: mulr_le0_ge0=> //; clear - qn; lra.
rewrite /aer_excess_barrier /aer_excess_offset.
clear - up bound step off; lra.
Qed.

(** Source for [aer_excess_initial_multiple]: blueprint ex:initialization.
    With several groups the estimate for the preceding
    source controls the extra coefficient of Z. *)
Theorem aer_excess_initial_multiple (P : nat) (I Z U a a0 b : R) :
    (1 <= P)%N -> 2 <= a0 -> a0 <= a <= 2*a0 ->
    0 <= I -> 0 <= Z -> U <= M*I -> 0 <= M ->
    1+2*(M+1) <= b -> Z <= (a0^+P)^-1*I ->
    0 <= F true b a I Z U.
Proof.
move=> p1 high /andP[lo top] ip zn cap mn big small.
have a1 : 1 <= a by lra.
have ap := lt_le_trans ltr01 a1.
have tiny : a^-1 <= 1 by rewrite invf_le1.
have a01 : 1 <= a0 by lra.
have base : a0 <= a0^+P by rewrite -[leLHS]expr1; exact (ler_weXn2l a01 p1).
have high0 : a0*Z <= I.
  apply: (le_trans (ler_wpM2r zn base)).
  have bp := exprn_gt0 P (lt_le_trans ltr01 a01).
  apply: (le_trans (ler_wpM2l (ltW bp) small)).
  by rewrite mulrA mulfV ?gt_eqF // mul1r.
have charge : a/64*Z <= I.
  apply: le_trans high0; apply: ler_wpM2r=> //; lra.
have half : I/2 <= I-Z by have := ler_wpM2r zn high; lra.
have up : 2*(M+1) <= B b a by rewrite /aer_excess_inverse_coefficient; lra.
have le := ler_pM (ltac:(by lra) : 0 <= 2*(M+1)) (divr_ge0 ip (ler0n R 2)) up half.
rewrite (_ : 2*(M+1)*(I/2) = M*I+I) in le; last by field.
rewrite /aer_excess_barrier /aer_excess_offset; lra.
Qed.
End ExcessInitialComparison.
