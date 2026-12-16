(** OpenAI (2026), Theorem 3.1. The curved case. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From OpenAI2026aer Require Import ExcessApplication ContactInterior InwardSignedCentre
  SignedStep SignedNoContact SignedRoute SignedOnChart SignedInterior SignedPhysical
  SignedInduction ExcessUniform.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SignedCurved.
Variables (R : realType) (n m j : nat) (k kappa : R).
Local Notation interior d := (@aer_contact_signed_interior R n m true j d k kappa).
Local Notation centre d := (@aer_inward_signed_centre R n m j d k kappa).
Local Notation step d := (@aer_signed_step R n m true j d k kappa).
Hypotheses (md : (0 < m <= n)%N) (jp : (2 <= j)%N) (kp : 0 < k) (ep : 0 < kappa).


(** Source for [aer_signed_curved_step]: blueprint ex:bands
    and pk:completion. In the curved case use the same
    positive curvature bound throughout the induction. *)
Lemma aer_signed_curved_step q :
    (0 < q)%N ->
    (forall d, (0 < d < q)%N -> exists C t0, interior d C t0) ->
    step q.
Proof.
move=> qp.
apply: (@aer_excess_uniform R n m true j q k kappa md jp qp (ltW kp) ep).
by [].
Qed.

(** Source for [aer_theorem_3_1_curved]: blueprint sx:signed,
    eq:sx:signed:ball and eq:sx:signed:conclusion. Apply the
    induction at smaller multiplicities and keep the bounds
    on the last two constants. The chart and the interior
    estimate use the same coefficient of the curvature term. *)
Theorem aer_theorem_3_1_curved q :
    (0 < q)%N -> exists C t0,
    [ /\ 1 <= C, 1 < t0 & interior q C t0 ].
Proof.
move=> qp.
have allq := @aer_signed_induction R n m j k kappa md jp kp ep
  (fun d dp => aer_signed_curved_step dp).
have stage := aer_signed_curved_step qp (fun d hd => allq d (andP hd).1).
clear allq; case: q qp stage=> [|q] // qp stage.
have flat : true = false -> k = 0 by [].
destruct (@aer_signed_route R n m true j q k kappa md jp (ltW kp) flat stage)
  as [Q0 [t0 [q1 fee _ cut]]].
destruct (@aer_signed_on_chart R n m true j q.+1 k kappa Q0 t0
  (andP md).2 qp jp (ltW kp) ep q1 fee cut) as [T [_ local0]].
destruct (@aer_signed_interior R n m true j q.+1 k kappa Q0 T kp ep local0)
  as [t [late law]].
by exists Q0,t.
Qed.

(** Source for [aer_signed_curved_centre]: blueprint
    eq:in:bulksigned. Use the same estimate in coordinates
    centred at the origin of the normal cylinder. *)
Corollary aer_signed_curved_centre q :
    (0 < q)%N -> exists C t0,
    [ /\ 1 <= C, 1 < t0 & centre q C t0 ].
Proof.
move=> qp.
have [C [t0 [large late est]]] := aer_theorem_3_1_curved qp.
exists C,t0; split=> //.
exact (@aer_contact_interior_signed_centre R n m true j q k kappa C t0 jp est).
Qed.
End SignedCurved.
