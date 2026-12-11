(** Giusti (2003), Lemma 2.3, (2.32)–(2.36), p. 59.
    Recenter on a stopped cube, decrease the level by the bound on
    its mean, and apply the preceding induction estimate at that level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealPower.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section ChildThreshold.
Variables (R : realType) (q : R).
Hypothesis hq : 1 < q.
Variable n : nat.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation beta k := ((q^-1)^+k).
Local Notation A := (giusti_jn_product q n).

Definition giusti_jn_retained_fraction k := 1-(2:R)^+n*tau k.+1.
Local Notation h := giusti_jn_retained_fraction.

Lemma giusti_2_3_retained_fraction_positive k : 0 < h k.
Proof.
have hRel := @giusti_2_3_relative_level R q hq n k.
apply: lt_trans _ hRel.
apply: divr_gt0.
- exact: (@giusti_jn_lambda_positive R q hq k).
exact: (@giusti_jn_lambda_positive R q hq k.+1).
Qed.

Lemma giusti_2_3_child_is_small (k : nat) (sigma stoppedMean childMean : R) :
  0 < sigma ->
  stoppedMean <= (2:R)^+n*sigma*tau k.+1 ->
  childMean <= 2*stoppedMean ->
  childMean <= (sigma*h k)*tau k.
Proof.
move=> hs hStop hChild.
have hScale := @giusti_2_3_next_stopping_level R q hq n k.
have h := @ler_wpM2l R 2 ltac:(by rewrite ler0n) _ _ hStop.
have h' := @ler_wpM2l R sigma (ltW hs) _ _ (ltW hScale).
have e1 : 2*((2:R)^+n*sigma*tau k.+1) = sigma*((2:R)^+n.+1*tau k.+1).
  rewrite exprS; ring.
have e2 : sigma*(tau k*(1-(2:R)^+n*tau k.+1)) = (sigma*giusti_jn_retained_fraction k)*tau k.
  rewrite /giusti_jn_retained_fraction; ring.
rewrite e1 in h.
rewrite e2 in h'.
exact: le_trans hChild (le_trans h h').
Qed.

Lemma giusti_2_3_child_level_ratio (k : nat) (sigma : R) :
  0 < sigma -> lam k/(sigma*h k) <= lam k.+1/sigma.
Proof.
move=> hs.
have hH := giusti_2_3_retained_fraction_positive k.
have hL := @giusti_jn_lambda_positive R q hq k.+1.
have hRel := ltW (@giusti_2_3_relative_level R q hq n k).
rewrite ler_pdivrMr in hRel; last exact hL.
rewrite ler_pdivrMr; last exact: mulr_gt0 hs hH.
have e : lam k.+1/sigma*(sigma*h k) = h k*lam k.+1.
  have eSigma : sigma^-1*sigma = 1 by rewrite mulVf ?lt0r_neq0.
  have -> : lam k.+1/sigma*(sigma*h k) = (sigma^-1*sigma)*(h k*lam k.+1) by ring.
  by rewrite eSigma mul1r.
by rewrite e.
Qed.

Theorem giusti_2_3_child_induction_estimate (k : nat) (sigma K J : R) :
  0 < sigma ->
  A k*real_power (lam k/(sigma*h k)) (lam k)*
    (real_power K (lam k-beta k)*real_power J (beta k)) <=
  A k*real_power (lam k.+1/sigma) (lam k)*
    (real_power K (lam k-beta k)*real_power J (beta k)).
Proof.
move=> hs.
have hR := giusti_2_3_child_level_ratio k hs.
have hL := @giusti_jn_lambda_positive R q hq k.
have hU : 0 <= lam k/(sigma*h k) :=
  divr_ge0 (ltW hL) (ltW (mulr_gt0 hs (giusti_2_3_retained_fraction_positive k))).
have hPower := @real_power_monotone R _ _ _ hU hR hL.
have hAk := ltW (@giusti_jn_product_positive R q hq n k).
apply: (@ler_wpM2r R _ (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _))).
exact: (@ler_wpM2l R _ hAk _ _ hPower).
Qed.
End ChildThreshold.
