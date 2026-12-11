(** Federer (1969), 4.5.9 (6), pp. 488–489. Bounded compact test
    coefficients and the scalar Lipschitz cutoff turn the local
    smoothing error into an error estimate for each weighted test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureIntegralUP
  MeasureIntegralComparison SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCutoffScalarError.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable B : set X.
Variables f u q : X -> R.
Variable k : R -> R.
Variables M L : R.

(** Source for [subgraph_cutoff_scalar_pointwise_error]: the integrands
    with k=beta_j or k(t)=t beta_j(t) in the proof of Federer 4.5.9 (6),
    pp. 488–489, satisfy a pointwise test error bound. *)
Local Lemma subgraph_cutoff_scalar_pointwise_error :
  0 <= M -> (forall x, `|q x| <= M) -> (forall x, ~ B x -> q x = 0) ->
  (forall a b, `|k a-k b| <= L * `|a-b|) -> forall x,
  `|k (u x) * q x - k (f x) * q x| <=
    (M * L) * (if pselect (B x) then `|u x - f x| else 0).
Proof.
move=> hM hQ hOff hK x.
case: pselect => hx; last by rewrite hOff // !mulr0 subrr normr0.
rewrite -mulrBl normrM [_ * `|q x|]mulrC.
have hN := normr_ge0 (k (u x) - k (f x)).
apply: le_trans (ler_wpM2r hN (hQ x)) _.
have h := ler_wpM2l hM (hK (u x) (f x)).
by rewrite mulrA in h.
Qed.

(** Source for [subgraph_cutoff_scalar_integral_error]: the weighted
    scalar tests on pp. 488–489 of Federer 4.5.9 converge with the
    local L^1 error on the compact base test support. This quantitative
    form follows by 2.4.4, p. 82, and uses the actual signed integral. *)
Lemma subgraph_cutoff_scalar_integral_error (a b c : R) :
  0 <= M -> (forall x, `|q x| <= M) -> (forall x, ~ B x -> q x = 0) ->
  (forall y z, `|k y-k z| <= L * `|y-z|) ->
  is_measure_integral mu (real_total_integrand (fun x => k (u x) * q x)) a%:E ->
  is_measure_integral mu (real_total_integrand (fun x => k (f x) * q x)) b%:E ->
  is_measure_integral mu (real_total_integrand
    (fun x => if pselect (B x) then `|u x - f x| else 0)) c%:E ->
  `|a-b| <= (M*L)*c.
Proof.
move=> hM hQ hOff hK hu hf hc.
pose F x := k (u x) * q x - k (f x) * q x.
pose G x := (M * L) * (if pselect (B x) then `|u x - f x| else 0).
have hF := real_total_integral_subtract hm hu hf.
have hG := real_total_integral_scale hm (M * L) hc.
have hPoint x : `|F x| <= G x :=
  subgraph_cutoff_scalar_pointwise_error hM hQ hOff hK x.
rewrite ler_norml; apply/andP; split.
- have hFN := real_total_integral_scale hm (-1) hF.
  have hN x : -1 * F x <= G x.
    rewrite mulN1r; apply: le_trans (ler_norm _) _.
    by rewrite normrN.
  have hLe := @measure_integral_monotone R X mu hm _ _ _ _ hFN hG
    (@real_total_pointwise_order_almost R X mu hm _ _ hN).
  have hLeR : - (a - b) <= (M * L) * c.
    by move: hLe; rewrite lee_fin mulN1r.
  by rewrite -lerN2 opprK.
- have hP x : F x <= G x := le_trans (ler_norm _) (hPoint x).
  have hLe := @measure_integral_monotone R X mu hm _ _ _ _ hF hG
    (@real_total_pointwise_order_almost R X mu hm _ _ hP).
  by move: hLe; rewrite lee_fin.
Qed.

End SubgraphCutoffScalarError.
