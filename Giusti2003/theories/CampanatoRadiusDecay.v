(** Giusti (2003), Lemma 7.3, p. 229, (7.41)–(7.42).
    Apply the geometric induction to the energy divided by the
    beta-power of the scale. The interval comparison then gives
    the estimate at any smaller radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions reals ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerSuccessor.
From Giusti2003 Require Import CampanatoIteration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section RadiusDecay.
Variable R : realType.
Variables (phi : R -> R) (q tau delta beta B limit : R).
Hypotheses (ht : 0 < tau) (ht1 : tau < 1) (hb : 0 < beta) (hbd : beta < delta) (hB : 0 <= B).
Hypothesis hPhi : forall r, 0 < r -> 0 <= phi r.
Hypothesis hStep : forall r, 0 < r -> r < limit ->
  phi (tau*r) <= real_power tau delta * phi r+B*real_power r beta.
Hypothesis hBetween : forall r k rho, 0 < r -> r < limit ->
  tau^+k.+1*r < rho -> rho < tau^+k*r -> phi rho <= q*phi (tau^+k*r).

Let theta := real_power tau beta.
Let weight := real_power tau (delta-beta).
Let mean_error := (theta*(1-weight))^-1.
Definition giusti_7_3_decay_constant := Order.max 1 q / theta * Order.max 1 mean_error.

Local Lemma power_of_scale k : real_power (tau^+k) beta = theta^+k.
Proof.
elim: k=> [|k ih]; first by rewrite !expr0 real_power_one_base.
rewrite !exprS (@real_power_product R tau (tau^+k) beta (ltW ht) (exprn_ge0 _ (ltW ht))).
by rewrite ih.
Qed.

Theorem giusti_7_3_radius_decay (r rho : R) : 0 < rho -> rho < r -> r < limit ->
  phi rho <= giusti_7_3_decay_constant * (real_power (rho/r) beta*phi r+B*real_power rho beta).
Proof.
move=> hRho hRhoR hR.
have hr := lt_trans hRho hRhoR.
have htheta : 0 < theta := real_power_strictly_positive beta ht.
have hw0 : 0 < weight := real_power_strictly_positive (delta-beta) ht.
have hw1 : weight < 1.
  rewrite -(real_power_one_base (delta-beta)).
  exact: (@real_power_strict_monotone R tau 1 (delta-beta) (ltW ht) ht1 ltac:(by rewrite subr_gt0)).
have eDelta : real_power tau delta = theta*weight.
  rewrite /theta /weight -real_power_add_exponents_positive // addrC subrK.
  by [].
pose radius k := tau^+k*r.
have hRad0 k : 0 < radius k by rewrite /radius mulr_gt0 ?exprn_gt0.
have hRadA k : radius k <= r.
  have hK := @exprn_ile1 R k tau (ltW ht) (ltW ht1).
  by move: (ler_wpM2r (ltW hr) hK); rewrite mul1r.
have hRadE k : real_power (radius k) beta = theta^+k*real_power r beta.
  rewrite /radius (@real_power_product R (tau^+k) r beta (exprn_ge0 _ (ltW ht)) (ltW hr)).
  by rewrite power_of_scale.
have hRadS k : radius k.+1 = tau*radius k by rewrite /radius exprS mulrA.
pose P k := phi (radius k)/theta^+k.
pose E := B*real_power r beta/theta.
have hE : 0 <= E := divr_ge0 (mulr_ge0 hB (real_power_nonnegative r beta)) (ltW htheta).
have hRec k : P k.+1 <= weight*P k+E.
  have h := @hStep (radius k) (hRad0 k) (le_lt_trans (hRadA k) hR).
  rewrite -hRadS eDelta hRadE in h.
  have hP : 0 < theta^+k by rewrite exprn_gt0.
  have hPS : 0 < theta^+k.+1 by rewrite exprn_gt0.
  rewrite /P (@ler_pdivrMr R (theta^+k.+1) _ _ hPS).
  have e : (weight*(phi (radius k)/theta^+k)+E)*theta^+k.+1 =
    theta*weight*phi (radius k)+B*(theta^+k*real_power r beta).
    rewrite /E exprS.
    field; by rewrite ?gt_eqF.
  by rewrite e.
have hP0 : P 0%N = phi r by rewrite /P /radius !expr0 mul1r divr1.
have hMain k := @giusti_7_3_geometric_iteration_bound R P weight E
  (ltW hw0) hw1 hE ltac:(by rewrite hP0; exact: @hPhi r hr) hRec k.
rewrite hP0 in hMain.
have hErr : E/(1-weight) = B*real_power r beta*mean_error.
  by rewrite /E /mean_error invfM -mulrA.
rewrite hErr in hMain.
have [k [hLow hHigh]] := @giusti_7_3_scale_interval R tau r rho ht ht1 hr hRho (ltW hRhoR).
pose Q := Order.max 1 q.
have hQ0 : 0 <= Q by rewrite /Q le_max ler01.
have hPhiK := @hPhi (radius k) (hRad0 k).
have hCompare : phi rho <= Q*phi (radius k).
  case: (ltP rho (radius k))=> hOpen.
  - apply: le_trans (@hBetween r k rho hr hR hLow hOpen) _.
    have hQq : q <= Q by rewrite /Q le_max lexx orbT.
    exact: (@ler_wpM2r R (phi (radius k)) hPhiK q Q hQq).
  have e : rho = radius k by apply/eqP; rewrite eq_le hHigh hOpen.
  have hQ1 : 1 <= Q by rewrite /Q le_max lexx.
  have hQm := @ler_wpM2r R (phi (radius k)) hPhiK 1 Q hQ1.
  rewrite mul1r in hQm; by rewrite e.
have hBoundK : phi (radius k) <= theta^+k*(phi r+B*real_power r beta*mean_error).
  rewrite mulrC -ler_pdivrMr ?exprn_gt0 //.
  exact: hMain.
pose S := real_power (rho/r) beta.
have hS : 0 <= S := real_power_nonnegative _ _.
have hThetaS : theta^+k <= S/theta.
  have hDiv : tau^+k.+1 <= rho/r.
    by rewrite ler_pdivlMr //; exact: ltW hLow.
  have hPow := @real_power_monotone R (tau^+k.+1) (rho/r) beta (exprn_ge0 _ (ltW ht)) hDiv hb.
  rewrite power_of_scale exprS mulrC in hPow.
  by rewrite ler_pdivlMr.
have hW : 0 <= 1-weight by rewrite subr_ge0 ltW.
have hMean0 : 0 <= mean_error.
  rewrite /mean_error invr_ge0; exact: mulr_ge0 (ltW htheta) hW.
have hData : 0 <= phi r+B*real_power r beta*mean_error.
  exact: addr_ge0 (@hPhi r hr) (mulr_ge0 (mulr_ge0 hB (real_power_nonnegative _ _)) hMean0).
have hTot := le_trans hCompare (@ler_wpM2l R Q hQ0 _ _
  (le_trans hBoundK (@ler_wpM2r R _ hData _ _ hThetaS))).
apply: le_trans hTot _.
have eSP : S*real_power r beta = real_power rho beta.
  have hRat : 0 <= rho/r := divr_ge0 (ltW hRho) (ltW hr).
  rewrite /S -(@real_power_product R (rho/r) r beta hRat (ltW hr)).
  by rewrite divfK ?gt_eqF.
have eFull : Q*(S/theta*(phi r+B*real_power r beta*mean_error)) =
    Q/theta*(S*phi r+B*real_power rho beta*mean_error).
  rewrite -eSP; ring.
have eBound : giusti_7_3_decay_constant * (S*phi r+B*real_power rho beta) =
    (Q/theta)*(Order.max 1 mean_error*(S*phi r+B*real_power rho beta)).
  by rewrite /giusti_7_3_decay_constant /Q mulrA.
rewrite eFull eBound.
apply: (@ler_wpM2l R (Q/theta) (divr_ge0 hQ0 (ltW htheta))).
have hC1 : 1 <= Order.max 1 mean_error by rewrite le_max lexx.
have hCM : mean_error <= Order.max 1 mean_error by rewrite le_max lexx orbT.
rewrite mulrDr.
apply: lerD.
- have hK := @ler_wpM2r R _ (mulr_ge0 hS (@hPhi r hr)) _ _ hC1.
  by rewrite mul1r in hK.
rewrite [B*real_power rho beta*mean_error]mulrC.
exact: (@ler_wpM2r R _ (mulr_ge0 hB (real_power_nonnegative _ _)) _ _ hCM).
Qed.
End RadiusDecay.
