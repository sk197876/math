(** Giusti (2003), Lemma 2.3, p. 61.
    Uniform bounds for the factor lambda_k^lambda_k and the inverse
    stopping powers occurring in the limit of (2.31). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra.
From Federer Require Import RealPower RealPowerExponentOrder.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors
  JohnNirenbergFactorBound JohnNirenbergChildSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section UniformScales.
Variables (R : realType) (p q : R).
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Variable n : nat.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation A := (giusti_jn_product q n).
Local Notation beta k := ((q^-1)^+k).
Local Notation B := (giusti_jn_product_base q n).

Lemma giusti_2_3_lambda_upper k : lam k <= p.
Proof.
have hq0 := lt_trans ltr01 hq.
have hQi : 0 <= q^-1 by rewrite invr_ge0 ltW.
rewrite (@giusti_jn_lambda_conjugate R q hq p k hConj).
rewrite -{2}[p]mulr1 ler_pM2l // lerBlDr.
by rewrite lerDl exprn_ge0.
Qed.

Lemma giusti_2_3_lambda_factor k : real_power (lam k) (lam k) <= real_power p p.
Proof.
have hL := @giusti_jn_lambda_ge_one R q hq k.
have hP := giusti_2_3_lambda_upper k.
apply: le_trans (@real_power_exponent_order_above_one R _ _ _ hL hP) _.
exact: (@real_power_monotone R _ _ _ (le_trans ler01 hL) hP hp).
Qed.

Lemma giusti_jn_product_ge_one k : 1 <= A k.
Proof.
have hq0 := lt_trans ltr01 hq.
have hQi : 0 <= q^-1 by rewrite invr_ge0 ltW.
have hB j : 1 <= B j.
  rewrite /giusti_jn_product_base; apply: mulr_ege1; apply: exprn_ege1; first exact: ltW hq.
  by rewrite ler1n.
have hF j : 1 <= real_power (B j) (beta j).
  rewrite -{1}(real_power_zero_exponent (B j)).
  exact: (@real_power_exponent_order_above_one R (B j) 0 _ (hB j) (exprn_ge0 j hQi)).
elim: k=> [|k IH]; first by rewrite giusti_jn_product_zero.
rewrite giusti_jn_product_step.
exact: mulr_ege1 IH (hF k.+1).
Qed.

Theorem giusti_2_3_inverse_stopping_powers_bounded :
  exists C : R, 0 < C /\ forall k,
    real_power (tau k.+1)^-1 (p*beta k.+1) <= C.
Proof.
have [C [hC hA]] := @giusti_2_3_products_bounded R q hq n.
have hT := mulr_gt0 hC hp.
exists (real_power (C * p) p); split; first exact: real_power_strictly_positive p hT.
move=> k.
have hq0 := lt_trans ltr01 hq.
have hQi : 0 <= q^-1 by rewrite invr_ge0 ltW.
have hQi1 : q^-1 <= 1.
  rewrite -{1}invr1 lef_pV2.
  - exact: ltW hq.
  - exact hq0.
  exact: ltr01.
have hBeta : beta k.+1 <= 1 := exprn_ile1 _ hQi hQi1.
have hL := @giusti_jn_lambda_ge_one R q hq k.+1.
have hLpow : real_power (lam k.+1) (beta k.+1) <= p.
  apply: le_trans (@real_power_exponent_order_above_one R _ _ _ hL hBeta) _.
  rewrite real_power_one_exponent; last exact: le_trans ler01 hL.
  exact: giusti_2_3_lambda_upper.
have hBase := @giusti_jn_product_base_positive R q hq n k.+1.
have hF : real_power (B k.+1) (beta k.+1) <= C.
  apply: le_trans _ (hA k.+1).
  rewrite giusti_jn_product_step -{1}[real_power (B k.+1) _]mul1r.
  exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (giusti_jn_product_ge_one k)).
have hTau := @giusti_jn_tau_positive R q hq n k.+1.
have e : (tau k.+1)^-1 = B k.+1 * lam k.+1.
  by rewrite /giusti_jn_tau invrK /giusti_jn_product_base [q^+k.+1*_]mulrC.
rewrite [p*beta k.+1]mulrC -(@giusti_jn_power_iterate R (tau k.+1)^-1 _ _
  ltac:(by rewrite invr_gt0)) e.
apply: (@real_power_monotone R _ _ _ (real_power_nonnegative _ _) _ hp).
rewrite (@real_power_product R _ _ _ (ltW hBase) (le_trans ler01 hL)).
exact: (@ler_pM R _ _ _ _ (real_power_nonnegative _ _) (real_power_nonnegative _ _) hF hLpow).
Qed.
End UniformScales.
