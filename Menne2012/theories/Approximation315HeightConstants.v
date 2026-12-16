(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    Keep the available transverse bound L in the low-ball estimate
    and require L <= 1/(Q+1) in the initial reduction of L.
    This retains the coefficient of the comparison height and
    makes the coefficient of the missing volume independent of Q. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra.
From Federer Require Import RealPower RealPowerExponentOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightConstants.
Variables (R : realType) (n Q : nat) (p L : R).
Local Notation volume := ((12:R)^+n).
Local Notation Qr := (Q%:R : R).
Local Notation C := ((Qr+1)*volume).

Theorem menne_3_15_height_constants :
  (0 < Q)%N -> 1 <= p -> 0 <= L <= (Qr+1)^-1 ->
  2*Qr + 2*real_power (2*C) p^-1 <= (12:R)^+n.+1*Qr /\
  (12*L)*real_power C p^-1 <= (12:R)^+n.+1.
Proof.
move=> Q0 p1 /andP [L0 Lsmall].
have Q1 : 1 <= Qr by rewrite ler1n.
have Qplus0 : 0 < Qr+1 by rewrite addr_gt0 ?ltr01 //; exact: lt_le_trans ltr01 Q1.
have p0 := lt_le_trans ltr01 p1.
have inv1 : p^-1 <= 1 by rewrite invf_le1.
have volume1 : 1 <= volume by rewrite exprn_ege1 ?ler1n.
have C1 : 1 <= C.
  apply: le_trans (_ : 1*volume <= C); first by rewrite mul1r.
  by apply: ler_wpM2r; [exact: le_trans ler01 volume1 | rewrite ler_wpDl].
have C2 : 1 <= 2*C.
  by apply: le_trans (_ : 1*C <= 2*C); [rewrite mul1r | rewrite ler_wpM2r ?ler1n //; exact: le_trans ler01 C1].
have cap z : 1 <= z -> real_power z p^-1 <= z.
  move=> z1.
  have z0 := le_trans ler01 z1.
  by move: (real_power_exponent_order_above_one z1 inv1); rewrite (real_power_one_exponent z0).
split.
- have term := ler_wpM2l (ler0n R 2) (cap (2*C) C2).
  have Q_volume := ler_wpM2l (le_trans ler01 Q1) volume1.
  have volume_Q := ler_wpM2r (le_trans ler01 volume1) Q1.
  rewrite exprS; lra.
- have factor0 : 0 <= 12*L by rewrite mulr_ge0 ?ler0n.
  apply: le_trans (ler_wpM2l factor0 (cap C C1)) _.
  have small : L*(Qr+1) <= 1.
    by move: (ler_wpM2r (ltW Qplus0) Lsmall); rewrite mulVf ?gt_eqF.
  rewrite exprS -!mulrA.
  have vol0 : 0 <= volume := le_trans ler01 volume1.
  apply: ler_wpM2l; first by rewrite ler0n.
  rewrite mulrA.
  by move: (ler_wpM2r vol0 small); rewrite mul1r.
Qed.

End HeightConstants.
