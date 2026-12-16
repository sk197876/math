(** Menne (2012), proof of Lemma 5.7(8), pp. 34–35.
    For a finite exponent, the large-ball and small-ball
    estimates have coefficients Q 12^(m+1) and Q 12^(m+2).
    This uses q >= 1 and Q >= 1, with the original
    superlevel factors 3 and 48. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra.
From Federer Require Import RealPower RealPowerExponentOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ComparisonHeightConstants.
Variables (R : realType) (m Q : nat) (p : R).
Local Notation Qr := (Q%:R : R).
Local Notation base := ((12:R)^+m).
Local Notation C := ((Qr+1)*base).

Theorem menne2012_5_7_8_height_constants :
  (0 < Q)%N -> 1 <= p ->
  [ /\ real_power (2*Qr) p^-1 <= 2*Qr,
    3*real_power (2*C) p^-1 <= Qr*(12:R)^+m.+1 &
    48*real_power C p^-1 <= Qr*(12:R)^+m.+2 ].
Proof.
move=> Q0 p1.
have Q1 : 1 <= Qr by rewrite ler1n.
have Q0r := le_trans (@ler01 R) Q1.
have base1 : 1 <= base by rewrite exprn_ege1 ?ler1n.
have base0 := le_trans (@ler01 R) base1.
have C0 : 0 <= C by rewrite mulr_ge0 ?addr_ge0 ?ler01.
have C1 : 1 <= C.
  have compare := ler_wpM2r base0 (lerD Q1 (@ler01 R)).
  by move: compare; rewrite addr0 mul1r; exact: le_trans base1.
have twice (z : R) : 1 <= z -> 1 <= 2*z.
  move=> z1; have h := ler_wpM2r (le_trans ler01 z1) (ltac:(by rewrite ler1n) : (1:R) <= 2).
  by move: h; rewrite mul1r; exact: le_trans z1.
have inv1 : p^-1 <= 1 by rewrite invf_le1 ?(lt_le_trans ltr01 p1).
have power_bound z : 1 <= z -> real_power z p^-1 <= z.
  move=> z1.
  have h := @real_power_exponent_order_above_one R z p^-1 1 z1 inv1.
  by rewrite (@real_power_one_exponent R z (le_trans ler01 z1)) in h.
split; first exact: power_bound _ (twice Qr Q1).
- apply: le_trans (ler_wpM2l (ler0n R 3) (power_bound _ (twice C C1))) _.
  rewrite exprS; nra.
- apply: le_trans (ler_wpM2l (ler0n R 48) (power_bound C C1)) _.
  rewrite !exprS; nra.
Qed.

End ComparisonHeightConstants.
