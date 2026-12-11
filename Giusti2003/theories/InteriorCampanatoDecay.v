(** Giusti (2003), section 10.2, (10.37) and (10.39).
    Apply the geometric iteration of Lemma 7.3 with the leading
    exponent two powers above the prescribed volume rate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions reals ring lra.
From Federer Require Import RealPower.
From Giusti2003 Require Import CampanatoRadiusDecay BoundaryCampanatoFrozenIteration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Theorem giusti_10_39_interior_campanato_decay (R : realType) (C beta : R) :
  0 <= C -> 0 < beta ->
  exists K, 0 <= K /\ forall (phi : R -> R) outer B G,
    0 < outer -> 0 <= B -> 0 <= G ->
    (forall r, 0 < r -> 0 <= phi r) ->
    (forall r t, 0 < t -> t <= r -> phi t <= phi r) ->
    (forall r t, 0 < t -> t <= r -> r <= outer ->
      phi t <= C*(real_power (t/r) (beta+2)*phi r+G*real_power r beta)) ->
    phi outer <= B*real_power outer beta ->
    forall t, 0 < t -> t <= outer -> phi t <= K*(B+G)*real_power t beta.
Proof.
move=> hC hb.
have hb1 : beta < beta+1 by rewrite ltrDl.
have h12 : beta+1 < beta+2 by rewrite ltrD2l ltr1n.
have [tau [/andP[ht ht1] hFixed]] := @giusti_10_11_choose_inner_ratio R C (beta+2) (beta+1) hC h12.
pose c0 := @giusti_7_3_decay_constant R 1 tau (beta+1) beta.
pose D := Order.max 1 c0.
pose P := real_power (2:R) beta.
pose K := D*(P+C).
have hD1 : 1 <= D by rewrite /D le_max lexx.
have hD0 := le_trans ler01 hD1.
have hD : c0 <= D by rewrite /D le_max lexx orbT.
have hP : 0 <= P := real_power_nonnegative _ _.
exists K; split; first exact (mulr_ge0 hD0 (addr_ge0 hP hC)).
move=> phi outer B G hOut hB hG hPos hMon hStep hB0 t hs hsO.
pose r := outer/2.
have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have hrO : r < outer by rewrite /r; lra.
have hK0 : P*B+C*G <= (P+C)*(B+G).
  have he : (P+C)*(B+G) = (P*B+C*G)+(P*G+C*B) by ring.
  by rewrite he lerDl; exact: addr_ge0 (mulr_ge0 hP hG) (mulr_ge0 hC hB).
have hK1 : D*(P*B+C*G)*real_power t beta <= K*(B+G)*real_power t beta.
  apply: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _).
  rewrite /K -mulrA.
  exact: (@ler_wpM2l R _ hD0 _ _ hK0).
have hIter s (hs0 : 0 < s) (hsO0 : s < outer) :
    phi (tau*s) <= real_power tau (beta+1)*phi s+(C*G)*real_power s beta.
  have hs1 := mulr_gt0 ht hs0.
  have hs2 : tau*s <= s by rewrite -{2}(mul1r s) (ler_pM2r hs0); exact: ltW ht1.
  have h := @hStep s (tau*s) hs1 hs2 (ltW hsO0).
  have et : (tau*s)/s=tau by rewrite -mulrA divff ?mulr1 ?gt_eqF.
  have e0 : C*(real_power tau (beta+2)*phi s+G*real_power s beta) =
      (C*real_power tau (beta+2))*phi s+(C*G)*real_power s beta by ring.
  rewrite et e0 in h.
  have h0 := real_power_nonnegative tau (beta+1).
  have h1 : real_power tau (beta+1)/2 <= real_power tau (beta+1).
    by rewrite (ler_pdivrMr _ _ (ltr0n R 2)); lra.
  exact: le_trans h (lerD (@ler_wpM2r R _ (hPos s hs0) _ _ (le_trans hFixed h1)) (lexx _)).
have hBetween s j q (hs0 : 0 < s) (_ : s < outer)
    (hLo : tau^+j.+1*s < q) (hHi : q < tau^+j*s) : phi q <= 1*phi (tau^+j*s).
  have hq := lt_trans (mulr_gt0 (exprn_gt0 _ ht) hs0) hLo.
  by rewrite mul1r; exact: hMon _ _ hq (ltW hHi).
case: (ltP t r)=> [htr|hrt].
- have h := @giusti_7_3_radius_decay R phi 1 tau (beta+1) beta (C*G) outer
    ht ht1 hb hb1 (mulr_ge0 hC hG) hPos hIter hBetween r t hs htr hrO.
  pose S := real_power (t/r) beta*phi r+(C*G)*real_power t beta.
  have hS0 : 0 <= S := addr_ge0 (mulr_ge0 (real_power_nonnegative _ _) (hPos r hr))
    (mulr_ge0 (mulr_ge0 hC hG) (real_power_nonnegative _ _)).
  apply: le_trans h (le_trans (@ler_wpM2r R S hS0 _ _ hD) _).
  apply: le_trans _ hK1.
  have hPr := le_trans (hMon outer r hr (ltW hrO)) hB0.
  have hM := @ler_wpM2l R _ (real_power_nonnegative (t/r) beta) _ _ hPr.
  have eA : real_power (t/r) beta*(B*real_power outer beta) = P*B*real_power t beta.
    have e0 : (t/r)*outer = 2*t by rewrite /r; field; rewrite ?gt_eqF //; apply/eqP; rewrite pnatr_eq0.
    have e1 : real_power (t/r) beta*real_power outer beta = P*real_power t beta.
      rewrite -(@real_power_product R (t/r) outer beta (divr_ge0 (ltW hs) (ltW hr)) (ltW hOut)) e0.
      by rewrite (@real_power_product R 2 t beta (ler0n R 2) (ltW hs)) /P.
    rewrite mulrCA e1; ring.
  rewrite eA in hM.
  have hS1 : S <= (P*B+C*G)*real_power t beta.
    rewrite /S mulrDl.
    exact: lerD hM (lexx _).
  have hS2 := @ler_wpM2l R _ hD0 _ _ hS1.
  by rewrite mulrA in hS2.
have hO2 : outer <= 2*t by move: hrt; rewrite /r (ler_pdivrMr _ _ (ltr0n R 2)) mulrC.
have hP0 := @real_power_monotone R outer (2*t) beta (ltW hOut) hO2 hb.
rewrite (@real_power_product R 2 t beta (ler0n R 2) (ltW hs)) -/P in hP0.
have hT := le_trans (hMon outer t hs hsO) hB0.
apply: le_trans hT (le_trans (@ler_wpM2l R _ hB _ _ hP0) _).
apply: le_trans _ hK1.
have e : B*(P*real_power t beta) = P*B*real_power t beta by ring.
rewrite e.
apply: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _).
have hPB := mulr_ge0 hP hB.
have hPBG : P*B <= P*B+C*G by rewrite lerDl mulr_ge0.
apply: le_trans hPBG _.
by rewrite -{1}(mul1r (P*B+C*G)); exact: (@ler_wpM2r R _ (addr_ge0 hPB (mulr_ge0 hC hG)) _ _ hD1).
Qed.
