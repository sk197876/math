(** Giusti (2003), Lemma 2.3, (2.31) and (2.36), pp. 58–60.
    The printed product A_k and the change of exponent in the
    induction from the stopped cubes to their parent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity RealPowerSuccessor.
From Giusti2003 Require Import JohnNirenbergScales.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section InductionFactors.
Variable R : realType.
Variable q : R.
Hypothesis hq : 1 < q.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q).
Local Notation beta k := ((q^-1)^+k).

Definition giusti_jn_product_base (n k : nat) : R :=
  q^+k*(2:R)^+(n+k*n.+1).

Definition giusti_jn_product (n k : nat) : R :=
  \prod_(j<k) real_power (giusti_jn_product_base n j.+1) (beta j.+1).

Lemma giusti_jn_product_base_positive n k : 0 < giusti_jn_product_base n k.
Proof.
have hq0 := lt_trans ltr01 hq.
rewrite /giusti_jn_product_base; apply: mulr_gt0; apply: exprn_gt0=> //.
Qed.

Lemma giusti_jn_product_zero n : giusti_jn_product n 0 = 1.
Proof. by rewrite /giusti_jn_product big_ord0. Qed.

Lemma giusti_jn_product_step n k :
  giusti_jn_product n k.+1 =
    giusti_jn_product n k * real_power (giusti_jn_product_base n k.+1) (beta k.+1).
Proof. by rewrite /giusti_jn_product big_ord_recr. Qed.

Lemma giusti_jn_product_positive n k : 0 < giusti_jn_product n k.
Proof.
elim: k=> [|k IH]; first by rewrite giusti_jn_product_zero ltr01.
rewrite giusti_jn_product_step; apply: mulr_gt0 IH _.
exact: real_power_strictly_positive (giusti_jn_product_base_positive n k.+1).
Qed.

Lemma giusti_jn_lambda_holding_exponent (p : R) k :
  p^-1+q^-1 = 1 -> lam k-beta k = p*(1-beta k).
Proof.
move=> hC; case: k=> [|k].
- by rewrite giusti_jn_lambda_zero expr0 subrr mulr0.
by rewrite giusti_jn_lambda_step addrK (@giusti_jn_lambda_conjugate R q hq p k hC).
Qed.

Lemma giusti_jn_beta_step k : beta k / q = beta k.+1.
Proof. by rewrite exprS mulrC. Qed.

Theorem giusti_2_3_induction_factor (n k : nat) :
  real_power (lam k.+1) (lam k) / real_power (tau n k.+1) (beta k.+1) =
  real_power (lam k.+1) (lam k.+1) *
    real_power (giusti_jn_product_base n k.+1) (beta k.+1).
Proof.
have hLam := @giusti_jn_lambda_positive R q hq k.+1.
have hBase := giusti_jn_product_base_positive n k.+1.
have hP := mulr_gt0 hBase hLam.
have e : tau n k.+1 = (giusti_jn_product_base n k.+1 * lam k.+1)^-1.
  by rewrite /giusti_jn_tau /giusti_jn_product_base [q^+k.+1*_]mulrC.
rewrite e (@real_power_inverse_base R _ _ hP) invrK
  (@real_power_product R _ _ _ (ltW hBase) (ltW hLam)).
rewrite [real_power (giusti_jn_product_base n k.+1) _ * _]mulrC mulrA.
by rewrite -(@real_power_add_exponents_positive R (lam k.+1) _ _ hLam)
  -[lam k+beta k.+1]giusti_jn_lambda_step.
Qed.
End InductionFactors.
