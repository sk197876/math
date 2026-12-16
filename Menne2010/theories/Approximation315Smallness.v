(** Menne (2010), proof of Lemma 3.15, p. 391.
    A positive choice of epsilon satisfies the three coarea
    inequalities and lies below the eight given thresholds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import FinitePositiveRadiusCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EpsilonChoice.
Variables (R : realType) (n Q : nat) (gamma delta1 : R).
Variable threshold : 'I_8 -> R.
Local Notation q := (Q%:R : R).
Local Notation dim := (n%:R : R).
Local Notation c e := (1-dim*e^+2).

(** The paper chooses epsilon sufficiently small. Explicit squared
    bounds give the same inequalities for every smaller epsilon. *)
Theorem menne_3_15_epsilon_exists :
  (0 < n)%N -> (0 < Q)%N -> 0 < gamma -> 0 < delta1 -> (forall i, 0 < threshold i) ->
  exists e : R, 0 < e /\ e <= (2*gamma)^-1 /\ (forall i, e <= threshold i) /\
    forall e1, 0 <= e1 <= e ->
      [ /\ q-1+delta1/2 <= c e1 * (q-1+delta1),
        q-1/2 <= c e1 * (q-1/4) & 1/2 <= c e1 ].
Proof.
move=> n0 Q0 gamma0 delta0 th_pos.
have dim0 : 0 < dim by rewrite ltr0n.
have q1 : 1 <= q by rewrite ler1n.
pose b := q-1+delta1.
pose d := q-1/4.
have b0 : 0 < b by rewrite /b; lra.
have fourth_lt_one : (1/4 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have d0 : 0 < d by rewrite /d; lra.
pose budget := Num.min (delta1/2/b) (Num.min ((1/4)/d) (1/2)).
have budget0 : 0 < budget.
  by rewrite /budget !lt_min !divr_gt0 ?ltr0n ?ltr01 ?delta0 ?b0 ?d0.
have budget_b : budget <= delta1/2/b by rewrite /budget ge_min lexx.
have budget_d : budget <= (1/4)/d by rewrite /budget !ge_min lexx !orbT.
have budget_half : budget <= 1/2 by rewrite /budget !ge_min lexx !orbT.
pose radius := Num.sqrt (budget/dim).
have radius0 : 0 < radius by rewrite /radius sqrtr_gt0 divr_gt0.
have gamma_inverse0 : 0 < (2*gamma)^-1 by rewrite invr_gt0 mulr_gt0 ?ltr0n.
have [rho [rho0 bounded_rho]] := @finite_common_positive_radius_bound R [the finType of 'I_8]
  (fun i r => r <= threshold i) (fun i => ex_intro _ (threshold i) (conj (th_pos i)
    (fun r hr => ltW (andP hr).2))).
pose e := Num.min (rho/2) (Num.min radius (2*gamma)^-1).
have e0 : 0 < e by rewrite /e !lt_min divr_gt0 ?ltr0n ?rho0 ?radius0 ?gamma_inverse0.
have e_gamma : e <= (2*gamma)^-1 by rewrite /e !ge_min lexx !orbT.
have e_radius : e <= radius by rewrite /e !ge_min lexx !orbT.
have e_rho : e <= rho/2 by rewrite /e ge_min lexx.
have e_rho_lt : e < rho.
  apply: le_lt_trans e_rho _.
  by rewrite ltr_pdivrMr ?ltr0n //; lra.
exists e; split=> //; split=> //; split.
  have range : 0 < e < rho by rewrite e0 e_rho_lt.
  exact: bounded_rho _ range.
move=> e1 /andP [e10 e1e].
have e1_radius := le_trans e1e e_radius.
have square : e1^+2 <= radius^+2 by rewrite (ler_sqr e10 (ltW radius0)).
have e1_sq := ler_wpM2l (ltW dim0) square.
have e1_budget : dim*e1^+2 <= budget.
  have radius_sq : radius^+2 = budget/dim.
    by rewrite /radius sqr_sqrtr ?divr_ge0 ?ltW.
  by move: e1_sq; rewrite radius_sq [dim*(budget/dim)]mulrC divfK ?gt_eqF.
split.
- have hb := le_trans e1_budget budget_b.
  rewrite ler_pdivlMr // in hb.
  rewrite mulrBl mul1r /b in hb *.
  lra.
- have hd := le_trans e1_budget budget_d.
  rewrite ler_pdivlMr // in hd.
  rewrite mulrBl mul1r /d in hd *.
  have arithmetic : (1/2 : R) = 1/4 + 1/4 by lra.
  rewrite arithmetic; lra.
- have := le_trans e1_budget budget_half.
  lra.
Qed.

End EpsilonChoice.
