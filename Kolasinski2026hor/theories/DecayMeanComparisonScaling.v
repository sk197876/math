(** Kolasiński, Lemma 9.23. Use the two energy bounds from
    eq:L1:3t in the nonlinear comparison estimate, and pass
    from the comparison ball of radius 2^5 rho to the radius s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayMeanComparisonScaling.
Variables (R : realType) (m : nat).
Variables (s rho Gamma Lambda t u v defect Lsmall Llarge : R).
Local Notation r := (32*rho).
Local Notation C := (64*Gamma*Num.max 1 (17*Lambda)).

Theorem mk2_9_23_restrict_mean_comparison :
  0 < s -> (rho = s \/ rho = 2*s) -> 0 <= Gamma -> 0 <= Lambda ->
  0 <= t -> 0 <= u <= t -> 0 <= v <= 4*t -> 0 <= defect -> Lsmall <= Llarge ->
  (r^+m.+1)^-1*Llarge <= Gamma*(r^+m)^-1*(defect+Lambda*(u^+2+v^+2)) ->
  (s^+m.+1)^-1*Lsmall <= C*(s^+m)^-1*(defect+t^+2).
Proof.
move=> s0 rho_value Gamma0 Lambda0 t0 /andP[u0 ut] /andP[v0 vt] defect0 small large.
have rho0 : 0 < rho by case: rho_value=> -> //; rewrite mulr_gt0 // ltr0n.
have r0 : 0 < r by rewrite mulr_gt0 // ltr0n.
have r_cap : r <= 64*s.
  case: rho_value=> ->.
  - by rewrite (ler_pM2r s0) ler_nat.
  have same : (32:R)*(2*s) = 64*s by ring.
  by rewrite same.
have t_square : 0 <= t^+2 by rewrite exprn_ge0.
have u_square : u^+2 <= t^+2 by rewrite ler_pXn2r ?nnegrE.
have v_square : v^+2 <= 16*t^+2.
  have compare : v^+2 <= (4*t)^+2 by rewrite ler_pXn2r ?nnegrE 1?mulr_ge0 ?ler0n.
  have value : (4*t)^+2 = 16*t^+2 by ring.
  by rewrite value in compare.
have squares : u^+2+v^+2 <= 17*t^+2.
  have compare := lerD u_square v_square.
  have value : t^+2+16*t^+2 = 17*t^+2 by ring.
  by rewrite value in compare.
pose energy := defect+Lambda*(u^+2+v^+2).
pose cap := Num.max 1 (17*Lambda)*(defect+t^+2).
have max1 : 1 <= Num.max 1 (17*Lambda) by rewrite le_max lexx.
have max17 : 17*Lambda <= Num.max 1 (17*Lambda) by rewrite le_max lexx orbT.
have cap0 : 0 <= cap by rewrite /cap mulr_ge0 //; [exact: le_trans ler01 max1|exact: addr_ge0 defect0 t_square].
have energy_cap : energy <= cap.
  apply: le_trans (lerD (lexx defect) (@ler_wpM2l R Lambda Lambda0 _ _ squares)) _.
  have a := @ler_wpM2r R defect defect0 _ _ max1.
  have b := @ler_wpM2r R (t^+2) t_square _ _ max17.
  have value : defect+Lambda*(17*t^+2) = 1*defect+(17*Lambda)*t^+2 by ring.
  rewrite value /cap mulrDr; exact: lerD a b.
have unscaled : Llarge <= Gamma*r*energy.
  have positive : 0 < (r^+m.+1)^-1 by rewrite invr_gt0 exprn_gt0.
  rewrite -(ler_pM2l positive).
  apply: le_trans large _.
  have same : (r^+m.+1)^-1*(Gamma*r*energy) = Gamma*(r^+m)^-1*energy.
    rewrite exprS invfM.
    have rearrange : (r^-1*(r^+m)^-1)*(Gamma*r*energy) =
        (r^-1*r)*(Gamma*(r^+m)^-1*energy) by ring.
    by rewrite rearrange mulVf ?gt_eqF // mul1r.
  by rewrite same.
have restrict : Lsmall <= Gamma*(64*s)*cap.
  apply: le_trans (le_trans small unscaled) _.
  rewrite -[Gamma*r*energy]mulrA -[Gamma*(64*s)*cap]mulrA.
  apply: (@ler_wpM2l R Gamma Gamma0).
  apply: le_trans (@ler_wpM2l R r (ltW r0) _ _ energy_cap) _.
  exact: (@ler_wpM2r R cap cap0 _ _ r_cap).
have factor0 : 0 <= (s^+m.+1)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have scaled := @ler_wpM2l R (s^+m.+1)^-1 factor0 _ _ restrict.
have same : (s^+m.+1)^-1*(Gamma*(64*s)*cap) = C*(s^+m)^-1*(defect+t^+2).
  rewrite /cap exprS invfM.
  have rearrange : (s^-1*(s^+m)^-1)*(Gamma*(64*s)*(Num.max 1 (17*Lambda)*(defect+t^+2))) =
      (s^-1*s)*(C*(s^+m)^-1*(defect+t^+2)) by ring.
  by rewrite rearrange mulVf ?gt_eqF // mul1r.
by rewrite same in scaled.
Qed.

End DecayMeanComparisonScaling.
