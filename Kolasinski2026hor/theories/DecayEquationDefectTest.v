(** Kolasiński, Lemma 9.19, eqs:LGg and THXg-v. Combine
    the equation on the good base with the omitted-base actions
    and the bound on the signed sheet remainders. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import NumericalSum NumericalSumOrder NumericalSumScale NonnegativeSum
  NonnegativeSumScale ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayEquationDefectTest.
Variables (R : realType) (J : choiceType) (Q : nat).
Variables (r e : J -> R) (F H P A B C L S V : R).
Local Notation q := (Q%:R : R).

Theorem mk2_9_19_equation_defect_test_bound :
  (0 < Q)%N -> 0 <= L -> (forall j, 0 <= e j) ->
  (forall j, `|r j| <= (L/2)*e j) ->
  nonnegative_sum setT (fun j => (e j)%:E) = S%:E ->
  numerical_sum setT (fun j => (r j)%:E) = Some P%:E ->
  F = H+A+B+q^-1*(P+V) ->
  `|H| <= (L/2)*C ->
  `|F| <= (L/2)*(C+S)+(`|A| + `|B|) + `|V|.
Proof.
move=> Q0 L0 e0 pointwise energy signed identity remainder.
have multiplier0 : 0 <= L/2 := divr_ge0 L0 (ler0n R 2).
have sum_energy : numerical_sum setT (fun j => (((L/2)*e j)%:E)) = Some ((L/2)*S)%:E.
  have positive j : (0 <= ((L/2)*e j)%:E)%E by rewrite lee_fin mulr_ge0 ?e0.
  rewrite numerical_sum_nonnegative; last by move=> j _; exact: positive j.
  under eq_fun do rewrite EFinM.
  rewrite nonnegative_sum_scale //; last by move=> j _; rewrite lee_fin.
  by rewrite energy -EFinM.
have sum_negative := @numerical_sum_negate R J setT (fun j => (r j)%:E).
rewrite signed /= in sum_negative.
have upper : P <= (L/2)*S.
  rewrite -lee_fin; apply: (@numerical_sum_values_mono R J setT _ _ _ _ _ signed sum_energy)=> j _.
  by rewrite lee_fin; exact: le_trans (ler_norm _) (pointwise j).
have lower : -P <= (L/2)*S.
  rewrite -lee_fin; apply: (@numerical_sum_values_mono R J setT _ _ _ _ _ sum_negative sum_energy)=> j _.
  change (is_true (((- r j)%:E <= ((L/2)*e j)%:E)%E)).
  rewrite lee_fin.
  apply: le_trans (ler_norm (-r j)) _.
  by rewrite normrN.
have remainder_sum : `|P| <= (L/2)*S by rewrite ler_norml lerNl lower upper.
have q0 : 0 < q by rewrite ltr0n.
have q_one : 1 <= q by rewrite ler1n.
have inverse1 : q^-1 <= 1.
  by rewrite -[leRHS]invr1 (@lef_pV2 R _ _ q0 ltr01).
have inverse0 : 0 <= q^-1 by rewrite invr_ge0 ltW.
have scaled : `|q^-1*(P+V)| <= (L/2)*S + `|V|.
  rewrite normrM (ger0_norm inverse0).
  have bound := @ler_wpM2r R `|P+V| (normr_ge0 _) _ _ inverse1.
  rewrite mul1r in bound.
  exact: le_trans bound (le_trans (ler_normD P V) (lerD remainder_sum (lexx _))).
rewrite identity.
have first := le_trans (ler_normD H A) (lerD remainder (lexx `|A|)).
have second := le_trans (ler_normD (H+A) B) (lerD first (lexx `|B|)).
have summed := le_trans (ler_normD (H+A+B) (q^-1*(P+V))) (lerD second scaled).
have regroup : (L/2)*C + `|A| + `|B|+((L/2)*S + `|V|) =
    (L/2)*(C+S)+(`|A| + `|B|) + `|V| by ring.
by rewrite regroup in summed.
Qed.

End DecayEquationDefectTest.
