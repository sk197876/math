(** Giusti (2003), Theorem 3.12, p. 98. For the quadratic
    estimate (10.22), iterate the first-order Sobolev exponent
    relation until a supercritical exponent is reached. Start at
    a slightly lower exponent in even dimension to avoid the
    critical case at an intermediate step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section SobolevEmbeddingExponents.
Variables (R : realType) (m : nat).
Hypothesis hm : (0 < m)%N.
Local Notation h := m./2.
Local Notation M := (m%:R : R).

Definition giusti_3_12_quadratic_embedding_exponent (j : nat) : R :=
  2*M / ((h-j).*2.+1%:R : R).
Local Notation p := giusti_3_12_quadratic_embedding_exponent.

Local Lemma giusti_3_12_double_half_bounds : (h.*2 <= m <= h.*2.+1)%N.
Proof.
have e a : (a <= a + odd m <= a.+1)%N.
  by case: (odd m); rewrite /= ?addn0 ?addn1 ?leqnn ?leqnSn.
by move: (e h.*2); rewrite addnC odd_double_half.
Qed.

Lemma giusti_3_12_initial_exponent : p 0%N <= 2.
Proof.
have /andP[_ hM] := giusti_3_12_double_half_bounds.
have hv : (0 < (h.*2.+1%:R : R)) by rewrite ltr0n.
rewrite /p subn0 (@ler_pdivrMr R _ _ _ hv) (ler_pM2l (ltr0n R 2)).
by rewrite ler_nat.
Qed.

Lemma giusti_3_12_exponent_above_one j : 1 < p j.
Proof.
have hM0 : 0 < M by rewrite ltr0n.
have hd : 0 < (((h-j).*2.+1)%:R : R) by rewrite ltr0n.
rewrite /p (@ltr_pdivlMr R _ _ _ hd) mul1r.
have hd1 : ((((h-j).*2).+1)%:R : R) <= (h.*2.+1%:R : R).
  by rewrite ler_nat ltnS leq_double leq_subr.
have hHalf : (h.*2.+1 < m.*2)%N.
  case: (eqVneq m 1%N)=> [->|hm1]; first by [].
  have hm2 : (1 < m)%N by rewrite ltn_neqAle eq_sym hm1 hm.
  have /andP[hH _] := giusti_3_12_double_half_bounds.
  have hLe : (h.*2.+1 <= m.+1)%N by rewrite -[h.*2.+1]addn1 -[m.+1]addn1 leq_add2r.
  apply: leq_ltn_trans hLe _.
  by rewrite -addnn -[m.+1]addn1 ltn_add2l.
have eM : (2:R)*M = m.*2%:R by rewrite -mul2n natrM.
by apply: le_lt_trans hd1 _; rewrite eM ltr_nat.
Qed.

Lemma giusti_3_12_terminal_exponent : p h = 2*M /\ M < p h.
Proof.
have hM0 : 0 < M by rewrite ltr0n.
rewrite /p subnn /= invr1 mulr1; split=> //.
lra.
Qed.

Lemma giusti_3_12_subcritical_step j : (j < h)%N ->
  p j < M /\ p j.+1 = M * p j / (M - p j).
Proof.
move=> hj.
have hM0 : 0 < M by rewrite ltr0n.
have [d ed] : exists d, (h-j)%N=d.+1.
  case e: (h-j)%N=> [|d]; last by exists d.
  by move: hj; rewrite -subn_gt0 e.
have hd : (h-j.+1)%N = d.
  by rewrite subnS ed.
pose z := (d.*2.+1%:R : R).
have hz : 0 < z by rewrite /z ltr0n.
have hz2 : 0 < z+2 by rewrite addr_gt0 ?ltr0n.
have eD : (d.+1.*2.+1%:R : R) = z+2.
  by rewrite /z doubleS -!natr1; ring.
have e : p j = 2*M/(z+2) by rewrite /p ed eD.
have e' : p j.+1 = 2*M/z by rewrite /p hd.
have hjm : p j < M.
  rewrite e (@ltr_pdivrMr R _ _ _ hz2).
  have eGap : M*(z+2)-2*M = M*z by ring.
  by rewrite -subr_gt0 eGap mulr_gt0.
split=> //.
have hGap : M - p j = M*z/(z+2).
  have eM : M = M*(z+2)/(z+2) by rewrite mulfK ?gt_eqF.
  rewrite {1}eM e -mulrBl; congr (_ / _); ring.
rewrite e' hGap e.
field.
rewrite ![1 + (d.*2%:R : R)]addrC !natr1.
by rewrite -/z (gt_eqF hz2) (gt_eqF hz) (gt_eqF hM0).
Qed.
End SobolevEmbeddingExponents.
