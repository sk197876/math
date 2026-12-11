(** Giusti (2003), Lemma 2.3, p. 60.
    Combine the two Holder inequalities in the estimate of the sum
    in (2.36), keeping the exact powers of the partition budget and mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import NonnegativeSum RealPower RealPowerSuccessor RealPowerLogarithm
  RealExponentialSealed.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors JohnNirenbergMassHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_jn_power_iterate (R : realType) (x p q : R) :
  0 < x -> real_power (real_power x p) q = real_power x (p*q).
Proof.
move=> hx; have hP := @real_power_strictly_positive R x p hx.
rewrite (@real_power_positive_base R (real_power x p) q hP)
  (@real_logarithm_power R x p hx) (@real_power_positive_base R x (p*q) hx).
congr (RealExponential.exponential _).
ring.
Qed.

Section ChildSum.
Variables (R : realType) (I : choiceType).
Variable D : set I.
Variables mass osc budget : I -> R.
Hypotheses (hM : forall i, D i -> 0 < mass i) (hA : forall i, D i -> 0 <= osc i)
  (hB : forall i, D i -> 0 <= budget i).
Variables p q : R.
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Local Notation Sum h := (nonnegative_sum D (fun i => (h i)%:E)).
Local Notation lam := (giusti_jn_lambda q).
Local Notation beta k := ((q^-1)^+k).
Local Notation power := (giusti_jn_cell_power mass osc p).

Theorem giusti_2_3_child_sum (k : nat) (K M : R) :
  0 < K -> 0 < M ->
  (forall i, D i -> power i <= real_power (budget i) p) ->
  (Sum (fun i => real_power (budget i) p) <= (real_power K p)%:E)%E ->
  (Sum mass <= M%:E)%E ->
  (Sum (fun i => real_power (budget i) (lam k-beta k) * real_power (osc i) (beta k)) <=
    (real_power K (lam k) * real_power M (beta k.+1))%:E)%E.
Proof.
move=> hK hMass hLocal hTotal hMbound.
have hq0 := lt_trans ltr01 hq.
have hQi : 0 < q^-1 by rewrite invr_gt0.
have hQi1 : q^-1 <= 1.
  rewrite -{1}invr1 lef_pV2.
  - exact: ltW hq.
  - exact hq0.
  exact: ltr01.
have hBeta : 0 < beta k := exprn_gt0 k hQi.
have hBeta1 : beta k <= 1 := exprn_ile1 k (ltW hQi) hQi1.
have hKp := real_power_strictly_positive p hK.
have hJ : (Sum power <= (real_power K p)%:E)%E.
  apply: le_trans _ hTotal.
  apply: nonnegative_sum_mono=> i hi.
  rewrite lee_fin; exact: hLocal.
have hL := @giusti_2_3_oscillation_mass_holder R I D mass osc hM hA
  p q (real_power K p) M hp hq0 hConj hKp hMass hJ hMbound.
rewrite (@real_power_root_cancel R K p (ltW hK) hp) in hL.
have hX : 0 < K*real_power M q^-1 := mulr_gt0 hK (real_power_strictly_positive _ hMass).
have hHolder := @giusti_2_3_child_oscillation_holder R I D budget osc hB hA
  p (beta k) (real_power K p) (K*real_power M q^-1)
  hp hBeta hBeta1 hKp hX hTotal hL.
have e := @giusti_jn_lambda_holding_exponent R q hq p k hConj.
rewrite e.
apply: le_trans hHolder _.
rewrite lee_fin.
have he : p*(1-beta k)+beta k = lam k by rewrite -e subrK.
have hMh := real_power_strictly_positive q^-1 hMass.
rewrite (@giusti_jn_power_iterate R K p _ hK)
  (@real_power_product R K (real_power M q^-1) _ (ltW hK) (ltW hMh))
  mulrA -(@real_power_add_exponents_positive R K _ _ hK) he
  (@giusti_jn_power_iterate R M q^-1 _ hMass)
  [q^-1*beta k]mulrC (@giusti_jn_beta_step R q k).
exact: lexx.
Qed.
End ChildSum.
