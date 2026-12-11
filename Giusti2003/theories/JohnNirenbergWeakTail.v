(** Giusti (2003), Lemma 2.3, (2.29) and (2.37), p. 61.
    The finite-depth bounds give the uniform weak L^p estimate. For
    small levels the original cube mass is a sufficient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealPower RealPowerDivision.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors
  JohnNirenbergChildSum JohnNirenbergFactorBound JohnNirenbergUniformScales
  JohnNirenbergTailNormalization JohnNirenbergScaleBand.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section WeakTail.
Variables (R : realType) (p q : R).
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Variable n : nat.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation beta k := ((q^-1)^+k).
Local Notation A := (giusti_jn_product q n).

Theorem giusti_2_3_weak_tail_from_depth_bounds :
  exists C : R, 0 < C /\
  forall (m J K : R) (tail : R -> \bar R),
    0 < m -> 0 <= J -> 0 <= K ->
    m*real_power (J/m) p <= real_power K p ->
    (forall sigma, 0 < sigma -> (tail sigma <= (J/sigma)%:E)%E) ->
    (forall sigma, 0 < sigma -> (tail sigma <= m%:E)%E) ->
    (forall k sigma, 0 < sigma -> J/m <= sigma*tau k ->
      (tail sigma <= (A k*real_power (lam k/sigma) (lam k)*
        (real_power K (lam k-beta k)*real_power J (beta k)))%:E)%E) ->
    forall sigma, 0 < sigma -> (tail sigma <= (C*real_power (K/sigma) p)%:E)%E.
Proof.
have [C1 [hC1 hA]] := @giusti_2_3_products_bounded R q hq n.
have [C2 [hC2 hTauBound]] := @giusti_2_3_inverse_stopping_powers_bounded R p q hp hq hConj n.
pose D := (2:R)^+n.
have hD : 0 < D by apply: exprn_gt0; rewrite ltr0n.
pose Cbig := C1*real_power p p*C2.
pose Csmall := real_power D p.
have hCb : 0 < Cbig := mulr_gt0 (mulr_gt0 hC1 (real_power_strictly_positive p hp)) hC2.
have hCs : 0 < Csmall := real_power_strictly_positive p hD.
exists (Cbig+Csmall); split; first exact: addr_gt0 hCb hCs.
move=> m J K tail hm hJ hK hBudget hMarkov hSize hDepth sigma hs.
pose B := real_power (K/sigma) p.
have hB : 0 <= B := real_power_nonnegative _ _.
case: (ltP 0 J)=> hJpos; last first.
  have e : J = 0 by apply/eqP; rewrite eq_le hJpos hJ.
  have hTail := hMarkov sigma hs.
  rewrite e mul0r in hTail.
  apply: le_trans hTail _; rewrite lee_fin.
  exact: mulr_ge0 (addr_ge0 (ltW hCb) (ltW hCs)) hB.
have hKpos : 0 < K.
  case: (ltP 0 K)=> // hK0.
  have e : K = 0 by apply/eqP; rewrite eq_le hK0 hK.
  rewrite e (real_power_zero_base (lt0r_neq0 hp)) in hBudget.
  have h := mulr_gt0 hm (real_power_strictly_positive p (divr_gt0 hJpos hm)).
  by move: (lt_le_trans h hBudget); rewrite ltxx.
case: (ltP (D*(J/m)) sigma)=> hLarge; last first.
  apply: le_trans (hSize sigma hs) _; rewrite lee_fin.
  have hSmall := @giusti_2_3_small_level_mass R p hp m J K sigma D
    hm hJ hK hs hD hLarge hBudget.
  apply: le_trans hSmall _.
  rewrite -mulrA (@real_power_product R D (K/sigma) p (ltW hD) (divr_ge0 hK (ltW hs))).
  rewrite -/Csmall -/B.
  apply: (@ler_wpM2r R B hB).
  by rewrite lerDr ltW.
have hUpper : J/m <= sigma*tau 0.
  rewrite giusti_jn_tau_zero -/D.
  rewrite ler_pdivlMr //.
  by rewrite mulrC; exact: ltW hLarge.
have [k /andP [hNext hCurrent]] := @giusti_2_3_scale_band R q hq n (J/m) sigma
  hs (divr_gt0 hJpos hm) hUpper.
have hDepth' := hDepth k sigma hs hCurrent.
rewrite -mulrA (@giusti_2_3_depth_normalization R p q hq hConj k K J sigma hKpos hJpos hs)
  -/B in hDepth'.
apply: le_trans hDepth' _; rewrite lee_fin.
pose E := real_power sigma (p/q)*J/real_power K p.
have hE0 : 0 <= E :=
  divr_ge0 (mulr_ge0 (real_power_nonnegative _ _) hJ) (real_power_nonnegative _ _).
have ht := @giusti_jn_tau_positive R q hq n k.+1.
have hE := @giusti_2_3_level_band_bound R p q hp hq hConj m J K sigma (tau k.+1)
  hm hJpos hKpos hs ht (ltW hNext) hBudget.
have hq0 := lt_trans ltr01 hq.
have hBeta : 0 < beta k by rewrite exprn_gt0 ?invr_gt0.
have hP := @real_power_monotone R _ _ _ hE0 hE hBeta.
have e : real_power (real_power (tau k.+1) (p/q))^-1 (beta k) =
    real_power (tau k.+1)^-1 (p*beta k.+1).
  have hInv : 0 < (tau k.+1)^-1 by rewrite invr_gt0.
  rewrite -(@real_power_inverse_base R _ _ ht) (@giusti_jn_power_iterate R _ _ _ hInv).
  congr (real_power (tau k.+1)^-1 _).
  by rewrite -mulrA [q^-1*beta k]mulrC (@giusti_jn_beta_step R q k).
rewrite e in hP.
have hRight := le_trans hP (hTauBound k).
have hLam := @giusti_2_3_lambda_factor R p q hp hq hConj k.
have hAt : 0 <= A k := ltW (@giusti_jn_product_positive R q hq n k).
have hCn : 0 <= real_power (lam k) (lam k) := real_power_nonnegative _ _.
have hPprod := @ler_pM R _ _ _ _ hAt hCn (hA k) hLam.
have hTot := @ler_pM R _ _ _ _ (mulr_ge0 hAt hCn) (real_power_nonnegative _ _) hPprod hRight.
have e' : A k*(real_power (lam k) (lam k)*B*real_power E (beta k)) =
    (A k*real_power (lam k) (lam k)*real_power E (beta k))*B by ring.
rewrite -/E e'.
apply: (@ler_wpM2r R B hB).
apply: le_trans hTot _.
by rewrite lerDl ltW.
Qed.
End WeakTail.
