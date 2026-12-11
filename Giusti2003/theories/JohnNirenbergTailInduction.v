(** Giusti (2003), Lemma 2.3, (2.31), pp. 58–60.
    The exponential-depth estimate follows by induction from the
    stopped partitions of the mean-zero oscillation problems. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import NonnegativeSum RealPower.
From Giusti2003 Require Import JohnNirenbergScales JohnNirenbergInductionFactors
  JohnNirenbergMassHolder JohnNirenbergChildThreshold JohnNirenbergTailStep
  JohnNirenbergWeakTail.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TailInduction.
Variables (R : realType) (I : choiceType) (S : Type).
Variables mass osc budget : S -> R.
Variable tail : S -> R -> \bar R.
Hypotheses (hM : forall s, 0 < mass s) (hJ : forall s, 0 <= osc s)
  (hK : forall s, 0 <= budget s).
Variables p q : R.
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Variable n : nat.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation A := (giusti_jn_product q n).
Local Notation beta k := ((q^-1)^+k).
Local Notation retain := (giusti_jn_retained_fraction q n).

Hypothesis hMarkov : forall s sigma, 0 < sigma ->
  (tail s sigma <= (osc s/sigma)%:E)%E.
Hypothesis hSingleton : forall s,
  mass s*real_power (osc s/mass s) p <= real_power (budget s) p.

Hypothesis hStopping : forall s k sigma,
  0 < sigma -> 0 < osc s -> osc s/mass s <= sigma*tau k.+1 ->
  exists (D : set I) (child : I -> S),
    (forall i, D i -> osc (child i)/mass (child i) <= (2:R)^+n.+1*sigma*tau k.+1) /\
    (nonnegative_sum D (fun i => (real_power (budget (child i)) p)%:E) <=
      (real_power (budget s) p)%:E)%E /\
    (nonnegative_sum D (fun i => (mass (child i))%:E) <=
      (osc s/(sigma*tau k.+1))%:E)%E /\
    (tail s sigma <= nonnegative_sum D (fun i => tail (child i) (sigma*retain k)))%E.

Lemma giusti_2_3_zero_budget_oscillation (s : S) :
  budget s = 0 -> osc s = 0.
Proof.
move=> hZero.
have h := hSingleton s.
rewrite hZero (real_power_zero_base (lt0r_neq0 hp)) in h.
case: (ltP 0 (osc s))=> hPos.
- have hR := divr_gt0 hPos (hM s).
  have hP := real_power_strictly_positive p hR.
  have h' := mulr_gt0 (hM s) hP.
  have h0 := lt_le_trans h' h.
  by move: h0; rewrite ltxx.
by apply/eqP; rewrite eq_le hPos hJ.
Qed.

Theorem giusti_2_3_iterated_tail_bound k (s : S) (sigma : R) :
  0 < sigma -> osc s/mass s <= sigma*tau k ->
  (tail s sigma <= (A k*real_power (lam k/sigma) (lam k)*
    (real_power (budget s) (lam k-beta k)*real_power (osc s) (beta k)))%:E)%E.
Proof.
elim: k s sigma=> [|k IH] s sigma hs hSmall.
- rewrite giusti_jn_product_zero giusti_jn_lambda_zero expr0 subrr
    real_power_zero_exponent !mul1r.
  have hInv : 0 <= sigma^-1 by rewrite invr_ge0 ltW.
  rewrite (@real_power_one_exponent R sigma^-1 hInv)
    (@real_power_one_exponent R (osc s) (hJ s)) mulrC.
  exact: hMarkov.
have hBeta : 0 < beta k.+1.
  apply: exprn_gt0; rewrite invr_gt0.
  exact: lt_trans ltr01 hq.
case: (ltP 0 (osc s))=> hJPos.
- have hKPos : 0 < budget s.
    case: (ltP 0 (budget s))=> // hB0.
    have e : budget s = 0 by apply/eqP; rewrite eq_le hB0 hK.
    by move: hJPos; rewrite (giusti_2_3_zero_budget_oscillation e) ltxx.
  have [D [child [hLower [hBudgetSum [hMassSum hCover]]]]] := @hStopping s k sigma hs hJPos hSmall.
  have hS := @giusti_2_3_parent_tail_step R I D (fun i => mass (child i))
    (fun i => osc (child i)) (fun i => budget (child i))
    (fun i _ => hM (child i)) (fun i _ => hJ (child i)) (fun i _ => hK (child i))
    p q hp hq hConj n k sigma (budget s) (osc s)
    (fun i => tail (child i) (sigma*retain k)) (tail s sigma)
    hs hKPos hJPos (fun i _ => hSingleton (child i)) hBudgetSum hMassSum.
  have hC i : D i -> (tail (child i) (sigma*retain k) <=
      (A k*real_power (lam k.+1/sigma) (lam k)*
        (real_power (budget (child i)) (lam k-beta k) * real_power (osc (child i)) (beta k)))%:E)%E.
    move=> hi.
    have hR := @giusti_2_3_retained_fraction_positive R q hq n k.
    have hS' := mulr_gt0 hs hR.
    have h' := @giusti_2_3_next_stopping_level R q hq n k.
    have h'' := @ler_wpM2l R sigma (ltW hs) _ _ (ltW h').
    have e1 : (2:R)^+n.+1*sigma*tau k.+1 = sigma*((2:R)^+n.+1*tau k.+1) by ring.
    have e2 : sigma*(tau k*(1-(2:R)^+n*tau k.+1)) = (sigma*retain k)*tau k.
      rewrite /giusti_jn_retained_fraction; ring.
    rewrite -e1 e2 in h''.
    have hInd := IH (child i) (sigma*retain k) hS' (le_trans (hLower i hi) h'').
    apply: le_trans hInd _.
    rewrite lee_fin.
    exact: (@giusti_2_3_child_induction_estimate R q hq n k sigma (budget (child i)) (osc (child i)) hs).
  have h := hS hC hCover.
  have eL : lam k.+1-beta k.+1 = lam k by rewrite giusti_jn_lambda_step addrK.
  by rewrite eL mulrA.
have e : osc s = 0 by apply/eqP; rewrite eq_le hJPos hJ.
have hZ := @hMarkov s sigma hs.
rewrite e mul0r in hZ.
by rewrite e (real_power_zero_base (lt0r_neq0 hBeta)) !mulr0.
Qed.
Theorem giusti_2_3_weak_tail_induction :
  (forall s sigma, 0 < sigma -> (tail s sigma <= (mass s)%:E)%E) ->
  exists C : R, 0 < C /\ forall s sigma, 0 < sigma ->
    (tail s sigma <= (C*real_power (budget s/sigma) p)%:E)%E.
Proof.
move=> hSize.
have [C [hC hUniform]] := @giusti_2_3_weak_tail_from_depth_bounds R p q hp hq hConj n.
exists C; split=> // s sigma hs.
exact: (@hUniform (mass s) (osc s) (budget s) (tail s)
  (hM s) (hJ s) (hK s) (hSingleton s)
  (fun t ht => @hMarkov s t ht) (fun t ht => @hSize s t ht)
  (fun k t => @giusti_2_3_iterated_tail_bound k s t) sigma hs).
Qed.
End TailInduction.
