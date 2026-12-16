(** MK2, Lemma 6.27(g), p. 27. The nested radii in the
    quantitative part of the proof. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealPower RealPowerExponentOrder RealPowerNaturalHausdorff
  HoStatement HoScaledNormLaws HoQ2Setup.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section TowerRadii.
Variable R : realType.
Variables (rho r : R) (q : nat).

Local Definition gap := (rho-r) / q.+1%:R.
Local Definition radius p := rho - p.+1%:R * gap.

Lemma mk2_6_27_tower_gap_laws :
  0 < r -> r < rho ->
  0 < gap /\ gap <= rho /\ radius q = r /\
  (forall p, (p <= q)%N -> r <= radius p < rho) /\
  (forall p, radius p - radius p.+1 = gap) /\
  rho / gap = q.+1%:R * (rho / (rho-r)).
Proof.
move=> hr hrr.
have hDiff : 0 < rho-r by rewrite subr_gt0.
have hden : 0 < (q.+1%:R : R) by rewrite ltr0n.
have hg : 0 < gap by rewrite /gap divr_gt0.
have hGapQ : q.+1%:R * gap = rho-r.
  by rewrite /gap mulrCA mulfV ?mulr1 // gt_eqF.
have hrQ : radius q = r.
  by rewrite /radius hGapQ opprB addrCA subrr addr0.
split=> //; split.
  have h1 : (1:R) <= q.+1%:R by rewrite ler1n.
  have h := ler_wpM2r (ltW hg) h1.
  rewrite mul1r hGapQ in h.
  by apply: le_trans h _; rewrite lerBlDr lerDl ltW.
split=> //; split.
  move=> p hp; apply/andP; split.
    have hpq : (p.+1%:R : R) <= q.+1%:R by rewrite ler_nat ltnS.
    have h := @ler_wpM2r R gap (ltW hg) _ _ hpq.
    rewrite -hrQ /radius.
    apply: lerD (lexx rho) _.
    by rewrite lerN2.
  rewrite /radius ltrBlDr ltrDl.
  by rewrite mulr_gt0 // ltr0n.
split.
  move=> p; rewrite /radius -[p.+2]addn1 natrD natr1; ring.
by rewrite /gap invf_div mulrCA.
Qed.
End TowerRadii.


Section TowerWeights.
Variables (R : realType) (T W : metricType R).
Variable N : W -> R.
Local Notation scaled := (@ho_scaled_norm R T W N).

(** Replace the gap weight by the outer radius in the last estimate
    of 6.27(g). The assumption [p < q] absorbs the factor from the
    Hölder part into the same power as the derivative weights. *)
Lemma mk2_6_27_tower_change_weight (K : set T) (v : T -> W) (x0 : T)
    (tau rho delta : R) p q :
  (forall w, 0 <= N w) -> K x0 -> 0 < tau -> tau <= rho -> delta <= 1 ->
  (p < q)%N ->
  ((rho ^+ p)%:E * scaled v K rho delta <=
    ((rho/tau) ^+ q)%:E * ((tau ^+ p)%:E * scaled v K tau delta))%E.
Proof.
move=> hN hx0 ht htr hd hpq.
pose L := rho/tau.
have hL : 1 <= L by rewrite /L ler_pdivlMr // mul1r.
have hL0 : 0 <= L := le_trans ler01 hL.
have hr : 0 < rho := lt_le_trans ht htr.
have e : rho = L * tau by rewrite /L mulfVK // gt_eqF.
have hRatio := @real_power_exponent_order_above_one R L delta 1 hL hd.
rewrite (real_power_one_exponent hL0) in hRatio.
have hPower : real_power rho delta <= L * real_power tau delta.
  rewrite {1}e (@real_power_product R L tau delta hL0 (ltW ht)).
  exact: (@ler_wpM2r R _ (real_power_nonnegative tau delta) _ _ hRatio).
have hScale := @ho_scaled_norm_weight R T W N v K tau rho delta L x0 hN hx0 hL hPower.
have hS0 : (0 <= scaled v K tau delta)%E.
  apply: le_trans (_ : ((N (v x0))%:E <= _)%E).
    by rewrite lee_fin.
  exact: ho_scaled_norm_ge_value hx0.
have hR0 : (0 <= (rho ^+ p)%:E)%E by rewrite lee_fin exprn_ge0 // ltW.
have hFactor : rho ^+ p * L <= L ^+ q * tau ^+ p.
  have ePow : rho ^+ p * L = L ^+ p.+1 * tau ^+ p by rewrite {1}e exprMn exprSr; ring.
  rewrite ePow.
  apply: (@ler_wpM2r R (tau ^+ p) (exprn_ge0 p (ltW ht))).
  rewrite -!(@real_power_natural_exponent R L _ hL0).
  by apply: real_power_exponent_order_above_one=> //; rewrite ler_nat.
have hScaledRho0 : (0 <= scaled v K rho delta)%E.
  apply: le_trans (_ : ((N (v x0))%:E <= _)%E).
    by rewrite lee_fin.
  exact: ho_scaled_norm_ge_value hx0.
have h := lee_pmul hR0 hScaledRho0 (lexx _) hScale.
rewrite muleA -EFinM in h.
apply: le_trans h _.
rewrite muleA -EFinM.
have hRhoL0 : (0 <= (rho ^+ p * L)%:E)%E by rewrite lee_fin mulr_ge0 // exprn_ge0 // ltW.
have hF := hFactor; rewrite -lee_fin in hF.
exact: lee_pmul hRhoL0 hS0 hF (lexx _).
Qed.
End TowerWeights.
