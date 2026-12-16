(** Menne (2010), proof of Lemma 3.15, p. 391.
    Choose the two cone openings in the order used in the paper.
    The radius factor is determined before Q and the Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra ring.
From Menne2010 Require Import MultilayerStatements ApproximationPreliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [menne_3_15_cone_opening]: Menne (2010), p. 391.
    Use the equivalent parameter kappa = sqrt(s^-2 - 1). *)
Local Lemma menne_3_15_cone_opening (R : realType) (kappa : R) :
  0 < kappa ->
  let s := (Num.sqrt (1 + kappa ^+ 2))^-1 in
  0 < s < 1 /\ s ^+ 2 * (1 + kappa ^+ 2) = 1.
Proof.
move=> k0 s.
have strict : 1 < 1+kappa ^+ 2 by rewrite ltrDl exprn_gt0.
have root : 1 < Num.sqrt (1+kappa ^+ 2).
  by rewrite -[1 in ltLHS]sqrtr1 ltr_sqrt //; exact: lt_trans ltr01 strict.
have root0 := lt_trans (ltr01 : 0 < (1 : R)) root.
split.
  by rewrite /s invr_gt0 root0 invr_lt1 ?unitfE ?gt_eqF.
rewrite /s exprVn sqr_sqrtr ?ltW ?(lt_trans ltr01 strict) //.
by rewrite mulVf ?gt_eqF ?(lt_trans ltr01 strict).
Qed.

(** Source for [menne_3_15_cone_constants]: Menne (2010), p. 391.
    Choose the first cone opening from delta4, obtain lambda312
    by 3.12, then narrow the difference from a horizontal cone
    as required by lambda312 and the prescribed Lipschitz bound. *)
Theorem menne_3_15_cone_constants (R : realType) (n : nat) (delta2 delta4 : R) :
  (0 < n)%N -> 0 < delta2 <= 1 -> 0 < delta4 <= 1 ->
  exists s0 kappa0 lambda312 : R,
    0 < s0 < 1 /\ 0 < kappa0 /\ s0 ^+ 2 * (1+kappa0 ^+ 2) = 1 /\
    2*kappa0 <= delta4 /\ menne_3_12_lambda n delta2 s0 lambda312 /\
    forall (Q : nat) (L : R), (0 < Q)%N -> 0 < L ->
      exists s kappa : R,
        0 < s < 1 /\ s0 <= s /\ 0 < kappa /\ s ^+ 2 * (1+kappa ^+ 2) = 1 /\
        2*kappa <= delta4 /\ 4*kappa <= lambda312/4 /\
        Num.sqrt Q%:R*kappa <= L /\ kappa <= L.
Proof.
move=> n0 range2 /andP [d40 d41].
pose k0 := delta4 / 2.
have k0_pos : 0 < k0 by rewrite /k0 divr_gt0 ?ltr0n.
pose s0 := (Num.sqrt (1 + k0 ^+ 2))^-1.
have [s0_range s0_eq] := menne_3_15_cone_opening k0_pos.
have [lambda312 lambda_law] := menne_3_12_lambda_exists n0 range2 s0_range.
have lambda0 := (andP lambda_law.1).1.
have d4_bound : 2*k0 <= delta4.
  by rewrite /k0 mulrC divfK ?pnatr_eq0.
exists s0, k0, lambda312; do 5!split=> //.
move=> Q L Q0 L0.
pose q := Num.sqrt (Q%:R : R).
have q0 : 0 < q by rewrite /q sqrtr_gt0 ltr0n.
have q1 : 1 <= q by rewrite /q -[1 in leLHS]sqrtr1 ler_sqrt ?ler0n // ler1n.
pose kappa := Num.min k0 (Num.min (lambda312/16) (L/q)).
have kappa0 : 0 < kappa by rewrite /kappa !lt_min k0_pos !divr_gt0 ?ltr0n ?lambda0 ?L0 ?q0.
have k_le0 : kappa <= k0 by rewrite /kappa ge_min lexx.
have k_lambda : kappa <= lambda312/16 by rewrite /kappa !ge_min lexx !orbT.
have k_L : kappa <= L/q by rewrite /kappa !ge_min lexx !orbT.
pose s := (Num.sqrt (1+kappa ^+ 2))^-1.
have [s_range s_eq] := menne_3_15_cone_opening kappa0.
have openings : s0 <= s.
  have root0 (x : R) : 0 < Num.sqrt (1+x^+2).
    rewrite sqrtr_gt0; apply: lt_le_trans ltr01 _.
    by rewrite lerDl sqr_ge0.
  rewrite /s0 /s (lef_pV2 (root0 k0) (root0 kappa)).
  apply: ler_wsqrtr; rewrite lerD2l (ler_sqr (ltW kappa0) (ltW k0_pos)).
  exact: k_le0.
have two : 0 <= (2 : R) by rewrite ler0n.
have four : 0 <= (4 : R) by rewrite ler0n.
have kappa_d4 := le_trans (ler_wpM2l two k_le0) d4_bound.
have kappa_lambda : 4*kappa <= lambda312/4.
  apply: le_trans (ler_wpM2l four k_lambda) _.
  have -> : 4*(lambda312/16) = lambda312/4 by field.
  exact: lexx _.
have kappa_L : q*kappa <= L by rewrite mulrC -ler_pdivlMr.
have kappa_L' : kappa <= L.
  apply: le_trans _ kappa_L.
  by have h := ler_wpM2r (ltW kappa0) q1; move: h; rewrite mul1r.
by exists s, kappa; repeat first [assumption | split].
Qed.
