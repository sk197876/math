(** Giusti (2003), Lemma 2.3, (2.31) and (2.36), pp. 59–60.
    Assemble the bound on the parent superlevel from the child bounds,
    their partition budget, and the total mass of the stopped cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import NonnegativeSum NonnegativeSumScale RealPower RealPowerSuccessor.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors
  JohnNirenbergMassHolder JohnNirenbergChildSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TailStep.
Variables (R : realType) (I : choiceType).
Variable D : set I.
Variables mass osc budget : I -> R.
Hypotheses (hM : forall i, D i -> 0 < mass i) (hA : forall i, D i -> 0 <= osc i)
  (hB : forall i, D i -> 0 <= budget i).
Variables p q : R.
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Variable n : nat.
Local Notation Sum h := (nonnegative_sum D (fun i => (h i)%:E)).
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation A := (giusti_jn_product q n).
Local Notation beta k := ((q^-1)^+k).
Local Notation power := (giusti_jn_cell_power mass osc p).

Theorem giusti_2_3_parent_tail_step (k : nat) (sigma K J : R)
    (level : I -> \bar R) (parent : \bar R) :
  0 < sigma -> 0 < K -> 0 < J ->
  (forall i, D i -> power i <= real_power (budget i) p) ->
  (Sum (fun i => real_power (budget i) p) <= (real_power K p)%:E)%E ->
  (Sum mass <= (J/(sigma*tau k.+1))%:E)%E ->
  (forall i, D i -> (level i <=
    (A k*real_power (lam k.+1/sigma) (lam k)*
      (real_power (budget i) (lam k-beta k) * real_power (osc i) (beta k)))%:E)%E) ->
  (parent <= nonnegative_sum D level)%E ->
  (parent <= (A k.+1*real_power (lam k.+1/sigma) (lam k.+1)*
    real_power K (lam k)*real_power J (beta k.+1))%:E)%E.
Proof.
move=> hs hK hJ hLocal hTotal hMass hLevel hCover.
pose M := J/(sigma*tau k.+1).
pose U := lam k.+1/sigma.
pose B := giusti_jn_product_base q n k.+1.
pose C := A k*real_power U (lam k).
have hTau := @giusti_jn_tau_positive R q hq n k.+1.
have hm := divr_gt0 hJ (mulr_gt0 hs hTau).
have hU : 0 < U := divr_gt0 (@giusti_jn_lambda_positive R q hq k.+1) hs.
have hB0 : 0 < B := @giusti_jn_product_base_positive R q hq n k.+1.
have hc : 0 <= C :=
  mulr_ge0 (ltW (@giusti_jn_product_positive R q hq n k)) (real_power_nonnegative _ _).
have hcE : (0 <= C%:E)%E by rewrite lee_fin.
have hSumm := @giusti_2_3_child_sum R I D mass osc budget hM hA hB p q hp hq hConj
  k K M hK hm hLocal hTotal hMass.
apply: le_trans hCover _.
have e i : (C*(real_power (budget i) (lam k-beta k) * real_power (osc i) (beta k)))%:E =
    (C%:E*(real_power (budget i) (lam k-beta k) * real_power (osc i) (beta k))%:E)%E.
  by rewrite EFinM.
have hUpper i : D i -> (level i <=
    C%:E*(real_power (budget i) (lam k-beta k) * real_power (osc i) (beta k))%:E)%E.
  move=> hi; rewrite -e; exact: hLevel.
have hBound := @nonnegative_sum_mono R I D _ _ hUpper.
apply: le_trans hBound _.
rewrite (@nonnegative_sum_scale R I D _ C hc); last first.
  move=> i hi; rewrite lee_fin.
  exact: (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)).
have hS := lee_wpmul2l hcE hSumm.
apply: le_trans hS _.
rewrite -EFinM lee_fin.
have eInv : (sigma*tau k.+1)^-1 = U*B.
  rewrite /tau /giusti_jn_tau invfM invrK /U /B /giusti_jn_product_base.
  ring.
have eM : M = J*(U*B) by rewrite /M eInv.
rewrite eM (@real_power_product R J (U*B) _ (ltW hJ) (mulr_ge0 (ltW hU) (ltW hB0)))
  (@real_power_product R U B _ (ltW hU) (ltW hB0)).
rewrite /C giusti_jn_product_step.
have eSplit : real_power U (lam k.+1) =
  real_power U (lam k)*real_power U (beta k.+1).
  by rewrite giusti_jn_lambda_step (@real_power_add_exponents_positive R U _ _ hU).
rewrite -/B -/U eSplit.
suff hEq : (A k * real_power U (lam k)) *
    (real_power K (lam k) * (real_power J (beta k.+1) *
      (real_power U (beta k.+1) * real_power B (beta k.+1)))) =
    (A k * real_power B (beta k.+1)) *
      (real_power U (lam k) * real_power U (beta k.+1)) *
      real_power K (lam k) * real_power J (beta k.+1).
  by rewrite hEq.
ring.
Qed.
End TailStep.
