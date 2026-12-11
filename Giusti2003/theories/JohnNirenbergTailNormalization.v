(** Giusti (2003), Lemma 2.3, (2.37), p. 61.
    Isolate the weak L^p factor from the finite-depth estimate using
    the conjugate-exponent identities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity RealPowerSuccessor.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors
  JohnNirenbergChildSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section TailNormalization.
Variables (R : realType) (p q : R).
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Local Notation lam := (giusti_jn_lambda q).
Local Notation beta k := ((q^-1)^+k).

Lemma giusti_2_3_conjugate_exponent_identity : p/q+1 = p.
Proof.
have h := congr1 (fun t : R => p*t) hConj.
by rewrite /= mulrDr mulfV ?lt0r_neq0 // mulr1 addrC in h.
Qed.

Lemma giusti_2_3_small_level_mass (m J K sigma C : R) :
  0 < m -> 0 <= J -> 0 <= K -> 0 < sigma -> 0 < C ->
  sigma <= C*(J/m) ->
  m*real_power (J/m) p <= real_power K p ->
  m <= real_power (C*K/sigma) p.
Proof.
move=> hm hJ hK hs hC hLevel hP.
have hSigma := divr_gt0 hs hC.
have hRatio : sigma/C <= J/m by rewrite ler_pdivrMr // [J/m*C]mulrC.
have hPow := @real_power_monotone R _ _ _ (ltW hSigma) hRatio hp.
have hB := le_trans (@ler_wpM2l R m (ltW hm) _ _ hPow) hP.
have hQ := real_power_strictly_positive p hSigma.
have e : C*K/sigma = K/(sigma/C).
  rewrite invfM invrK; ring.
rewrite e (@real_power_division R K (sigma/C) p hK hSigma).
by rewrite ler_pdivlMr.
Qed.

Theorem giusti_2_3_depth_normalization (k : nat) (K J sigma : R) :
  0 < K -> 0 < J -> 0 < sigma ->
  real_power (lam k/sigma) (lam k)*
    (real_power K (lam k-beta k)*real_power J (beta k)) =
  real_power (lam k) (lam k) * real_power (K/sigma) p *
    real_power (real_power sigma (p/q)*J/real_power K p) (beta k).
Proof.
move=> hK hJ hs.
have hLam := @giusti_jn_lambda_positive R q hq k.
have hKp := real_power_strictly_positive p hK.
have hSp := real_power_strictly_positive (p/q) hs.
rewrite (@real_power_division R (lam k) sigma _ (ltW hLam) hs)
  (@real_power_division R K sigma _ (ltW hK) hs)
  (@real_power_division R (real_power sigma (p/q)*J) (real_power K p) _
    (mulr_ge0 (ltW hSp) (ltW hJ)) hKp)
  (@real_power_product R (real_power sigma (p/q)) J _ (ltW hSp) (ltW hJ))
  (@giusti_jn_power_iterate R sigma (p/q) _ hs) (@giusti_jn_power_iterate R K p _ hK).
have eK : real_power K p / real_power K (p*beta k) = real_power K (lam k-beta k).
  rewrite -(@real_power_negative_exponent R K (p*beta k) hK)
    -(@real_power_add_exponents_positive R K _ _ hK)
    (@giusti_jn_lambda_holding_exponent R q hq p k hConj).
  by rewrite mulrBr mulr1.
have eS : real_power sigma ((p/q)*beta k) / real_power sigma p = (real_power sigma (lam k))^-1.
  rewrite -(@real_power_negative_exponent R sigma p hs)
    -(@real_power_add_exponents_positive R sigma _ _ hs)
    -(@real_power_negative_exponent R sigma (lam k) hs).
  congr (real_power sigma _).
  rewrite (@giusti_jn_lambda_conjugate R q hq p k hConj) exprS.
  ring.
rewrite -eK -eS.
ring.
Qed.

Lemma giusti_2_3_level_band_bound (m J K sigma t : R) :
  0 < m -> 0 < J -> 0 < K -> 0 < sigma -> 0 < t ->
  sigma*t <= J/m ->
  m*real_power (J/m) p <= real_power K p ->
  real_power sigma (p/q)*J/real_power K p <= (real_power t (p/q))^-1.
Proof.
move=> hm hJ hK hs ht hLevel hBudget.
have hq0 := lt_trans ltr01 hq.
have hF := divr_gt0 hp hq0.
have hU := divr_gt0 hJ hm.
have hKp := real_power_strictly_positive p hK.
have hUp : sigma <= (J/m)/t by rewrite ler_pdivlMr.
have hS := @real_power_monotone R sigma _ (p/q) (ltW hs) hUp hF.
rewrite (@real_power_division R (J/m) t (p/q) (ltW hU) ht) in hS.
have hJp : real_power (J/m) (p/q)*J = m*real_power (J/m) p.
  pose U := J/m.
  have e : J = m*U by rewrite /U mulrC divfK ?lt0r_neq0.
  transitivity (real_power U (p/q)*(m*U)).
  - by rewrite -e.
  have hUe : real_power U (p/q)*U = real_power U p.
    transitivity (real_power U (p/q)*real_power U 1).
    - by rewrite (@real_power_one_exponent R U (ltW hU)).
    by rewrite -(@real_power_add_exponents_positive R U _ _ hU) giusti_2_3_conjugate_exponent_identity.
  by rewrite [real_power U _*(m*U)]mulrCA hUe.
have hPos := real_power_strictly_positive (p/q) ht.
have hInv : 0 <= (real_power t (p/q))^-1 by rewrite invr_ge0 ltW.
rewrite ler_pdivrMr //.
apply: le_trans (@ler_wpM2r R J (ltW hJ) _ _ hS) _.
rewrite mulrAC hJp [_ * real_power K p]mulrC.
exact: (@ler_wpM2r R _ hInv _ _ hBudget).
Qed.
End TailNormalization.
