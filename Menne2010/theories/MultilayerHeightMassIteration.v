(** Menne (2010), proof of Lemma 3.12(1), pp. 386–387.
    The closed-ball estimate at a geometric radius supplies the cone
    hypothesis for the zero-offset application at that radius. This
    yields the estimate at every smaller positive radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Menne2010 Require Import MultilayerHeightRadiusIteration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MultilayerHeightMassIteration.
Variable R : realType.

Theorem menne_3_12_iterate_height_mass (lambda t : R) (admissible bounded : R -> Prop) :
  0 < lambda < 1 -> 0 < t -> admissible t ->
  (forall u tau, 0 < u <= t -> admissible u -> lambda^+2*u <= tau <= lambda*u -> bounded tau) ->
  (forall u, 0 < u <= lambda*t -> bounded u -> admissible u) ->
  forall tau, 0 < tau <= lambda*t -> bounded tau.
Proof.
move=> lambda_range t0 initial step restart tau /andP[tau0 tau_t].
have [lambda0 lambda1] := andP lambda_range.
pose a j := lambda^+j*t.
have next j : a j.+1 = lambda*a j by rewrite /a exprS mulrA.
have a0 j : 0 < a j by rewrite /a mulr_gt0 ?exprn_gt0.
have decrease j : a j.+1 <= a j by rewrite next -{2}(mul1r (a j)) ler_pM2r ?a0 ?ltW.
have a_t j : a j <= t.
  by elim: j=> [|j ih]; [rewrite /a expr0 mul1r | exact: le_trans (decrease j) ih].
have a_lambda_t j : a j.+1 <= lambda*t.
  by rewrite next; exact: (@ler_wpM2l R lambda (ltW lambda0) _ _ (a_t j)).
have a_admissible j : admissible (a j).
  elim: j=> [|j ih]; first by rewrite /a expr0 mul1r.
  apply: restart (andb_true_intro (conj (a0 j.+1) (a_lambda_t j))) _.
  apply: (step (a j) _ (andb_true_intro (conj (a0 j) (a_t j))) ih).
  rewrite next lexx andbT ler_pM2r ?a0 //.
  by rewrite expr2 -{3}(mulr1 lambda) ler_pM2l ?ltW.
have half_range : 0 < tau/2 <= lambda*t/2.
  by rewrite divr_gt0 ?ltr0n // ler_pM2r ?invr_gt0 ?ltr0n.
have [j /andP[lower upper]] := @menne_3_12_distance_radius R lambda t (tau/2) lambda_range t0 half_range.
have range : lambda^+2*a j <= tau <= lambda*a j.
  apply/andP; split.
  - by move: lower; rewrite -/a ler_pM2r ?invr_gt0 ?ltr0n.
  - by move: upper; rewrite -/a ler_pM2r ?invr_gt0 ?ltr0n.
exact: (step (a j) tau (andb_true_intro (conj (a0 j) (a_t j))) (a_admissible j) range).
Qed.

End MultilayerHeightMassIteration.
