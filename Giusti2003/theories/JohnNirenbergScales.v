(** Giusti (2003), Lemma 2.3, pp. 58–59.
    The geometric exponents lambda_k and stopping levels tau_k in
    (2.30)–(2.35). The root of the dyadic subdivision has depth zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Scales.
Variable R : realType.
Variable q : R.
Hypothesis hq : 1 < q.

Definition giusti_jn_lambda (k : nat) : R :=
  \sum_(j<k.+1) (q^-1)^+j.

Definition giusti_jn_tau (n k : nat) : R :=
  ((2:R)^+(n+k*n.+1) * q^+k * giusti_jn_lambda k)^-1.

Lemma giusti_jn_lambda_zero : giusti_jn_lambda 0 = 1.
Proof. by rewrite /giusti_jn_lambda big_ord1 expr0. Qed.

Lemma giusti_jn_lambda_step k :
  giusti_jn_lambda k.+1 = giusti_jn_lambda k + (q^-1)^+k.+1.
Proof. by rewrite /giusti_jn_lambda big_ord_recr. Qed.

Lemma giusti_jn_lambda_ge_one k : 1 <= giusti_jn_lambda k.
Proof.
have hq0 : 0 <= q := ltW (lt_trans ltr01 hq).
elim: k=> [|k IH]; first by rewrite giusti_jn_lambda_zero.
rewrite giusti_jn_lambda_step.
apply: le_trans IH _.
by rewrite lerDl exprn_ge0 ?invr_ge0.
Qed.

Lemma giusti_jn_lambda_positive k : 0 < giusti_jn_lambda k.
Proof. exact: lt_le_trans ltr01 (giusti_jn_lambda_ge_one k). Qed.

Lemma giusti_jn_lambda_geometric k :
  (1-q^-1)*giusti_jn_lambda k = 1-(q^-1)^+k.+1.
Proof.
elim: k=> [|k IH]; first by rewrite giusti_jn_lambda_zero mulr1 expr1.
rewrite giusti_jn_lambda_step mulrDr IH [(_^-1)^+k.+2]exprS.
ring.
Qed.

Lemma giusti_jn_lambda_conjugate (p : R) k :
  p^-1+q^-1 = 1 -> giusti_jn_lambda k = p*(1-(q^-1)^+k.+1).
Proof.
move=> hC.
have hp : p != 0.
  apply/eqP=> h; move: hC; rewrite h invr0 add0r=> hC.
  have hq0 : 0 < q := lt_trans ltr01 hq.
  have e := congr1 (fun t : R => q*t) hC.
  by move: hq; rewrite -[q]mulr1 -e mulfV ?lt0r_neq0 ?ltxx.
have e : 1-q^-1 = p^-1 by rewrite -{1}hC addrK.
have h := giusti_jn_lambda_geometric k.
rewrite e in h.
have h' := congr1 (fun t : R => p*t) h.
by rewrite /= mulrA mulfV // mul1r in h'.
Qed.

Lemma giusti_jn_weighted_lambda_step k :
  q^+k.+1*giusti_jn_lambda k.+1 = q^+k.+1*giusti_jn_lambda k+1.
Proof.
have hq0 : 0 < q := lt_trans ltr01 hq.
by rewrite giusti_jn_lambda_step mulrDr -exprMn mulfV ?lt0r_neq0 // expr1n.
Qed.

Lemma giusti_jn_tau_positive n k : 0 < giusti_jn_tau n k.
Proof.
rewrite /giusti_jn_tau invr_gt0 !mulr_gt0 ?exprn_gt0 ?ltr0n //.
- exact: lt_trans ltr01 hq.
exact: giusti_jn_lambda_positive.
Qed.

Lemma giusti_jn_tau_zero n : giusti_jn_tau n 0 = (2:R)^-n.
Proof. by rewrite /giusti_jn_tau mul0n addn0 expr0 !mulr1 giusti_jn_lambda_zero mulr1. Qed.
Lemma giusti_jn_lambda_ratio k :
  1-(q^+k.+1*giusti_jn_lambda k.+1)^-1 =
    giusti_jn_lambda k/giusti_jn_lambda k.+1.
Proof.
have hL := lt0r_neq0 (giusti_jn_lambda_positive k.+1).
rewrite invfM -exprVn -{1}(divff hL) -mulrBl.
have -> : giusti_jn_lambda k.+1 - (q^-1)^+k.+1 = giusti_jn_lambda k
  by rewrite giusti_jn_lambda_step addrK.
by [].
Qed.

Lemma giusti_2_3_relative_level (n k : nat) :
  giusti_jn_lambda k/giusti_jn_lambda k.+1 <
    1-(2:R)^+n*giusti_jn_tau n k.+1.
Proof.
have hq0 : 0 < q := lt_trans ltr01 hq.
have hQ : 0 < q^+k.+1 by rewrite exprn_gt0.
have hL := giusti_jn_lambda_positive k.+1.
have hP : 0 < (q^+k.+1*giusti_jn_lambda k.+1)^-1 by rewrite invr_gt0 mulr_gt0.
rewrite -giusti_jn_lambda_ratio ltrD2l ltrN2.
rewrite /giusti_jn_tau -mulrA invfM mulrA.
have hE : (0 : R) < (2:R)^+(n+k.+1*n.+1) by apply: exprn_gt0; rewrite ltr0n.
have hS : (2:R)^+n / (2:R)^+(n+k.+1*n.+1) < 1.
  rewrite ltr_pdivrMr // mul1r.
  rewrite ltr_eXn2l ?ltr1n // -{1}(addn0 n) ltn_add2l.
  by rewrite muln_gt0.
by rewrite -{2}[(q^+k.+1*giusti_jn_lambda k.+1)^-1]mul1r ltr_pM2r.
Qed.

Theorem giusti_2_3_next_stopping_level (n k : nat) :
  (2:R)^+n.+1*giusti_jn_tau n k.+1 <
    giusti_jn_tau n k*(1-(2:R)^+n*giusti_jn_tau n k.+1).
Proof.
have hq0 : 0 < q := lt_trans ltr01 hq.
pose H := (2:R)^+(n+k*n.+1)*q^+k.
have hH : 0 < H by rewrite /H mulr_gt0 ?exprn_gt0 ?ltr0n.
have hL := giusti_jn_lambda_positive k.
have hU := giusti_jn_lambda_positive k.+1.
have hD : 0 < (2:R)^+n.+1 by apply: exprn_gt0; rewrite ltr0n.
have e1 : (2:R)^+n.+1*giusti_jn_tau n k.+1 =
    (q*(H*giusti_jn_lambda k.+1))^-1.
  have e : (2:R)^+(n+k.+1*n.+1)*q^+k.+1*giusti_jn_lambda k.+1 =
      (2:R)^+n.+1*(q*(H*giusti_jn_lambda k.+1)).
    have en : (n+k.+1*n.+1 = (n+k*n.+1)+n.+1)%N.
      by rewrite mulSnr addnA.
    rewrite /H en exprD [q^+k.+1]exprS.
    ring.
  pose D := (2:R)^+n.+1.
  pose P := q*(H*giusti_jn_lambda k.+1).
  rewrite /giusti_jn_tau e.
  change (D*(D*P)^-1 = P^-1).
  rewrite invfM.
  have -> : D*(D^-1*P^-1) = (D*D^-1)*P^-1 by ring.
  by rewrite mulfV ?mul1r // lt0r_neq0.
have e2 : giusti_jn_tau n k*(giusti_jn_lambda k/giusti_jn_lambda k.+1) =
    (H*giusti_jn_lambda k.+1)^-1.
  change ((H*giusti_jn_lambda k)^-1*(giusti_jn_lambda k/giusti_jn_lambda k.+1) =
    (H*giusti_jn_lambda k.+1)^-1).
  rewrite [(H*giusti_jn_lambda k)^-1]invfM [(H*giusti_jn_lambda k.+1)^-1]invfM.
  have -> : (H^-1*(giusti_jn_lambda k)^-1)*
      (giusti_jn_lambda k*(giusti_jn_lambda k.+1)^-1) =
    ((giusti_jn_lambda k)^-1*giusti_jn_lambda k)*(H^-1*(giusti_jn_lambda k.+1)^-1) by ring.
  by rewrite mulVf ?mul1r // lt0r_neq0.
apply: lt_trans (_ : (2:R)^+n.+1*giusti_jn_tau n k.+1 <
    giusti_jn_tau n k*(giusti_jn_lambda k/giusti_jn_lambda k.+1)) _.
- have hProd := mulr_gt0 hH hU.
  rewrite e1 e2 ltf_pV2.
  + by rewrite -{1}[H*giusti_jn_lambda k.+1]mul1r ltr_pM2r.
  + exact: (mulr_gt0 hq0 hProd).
  + exact hProd.
by rewrite ltr_pM2l ?giusti_jn_tau_positive // giusti_2_3_relative_level.
Qed.
End Scales.
