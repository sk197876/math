(** OpenAI (2026), Theorem 3.1. Induction on the reference multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From OpenAI2026aer Require Import ExcessApplication ContactInterior InwardSignedCentre
  SignedStep SignedNoContact SignedRoute SignedOnChart SignedInterior.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SignedInduction.
Variables (R : realType) (n m j : nat) (k kappa : R).
Local Notation interior d := (@aer_contact_signed_interior R n m true j d k kappa).
Local Notation centre d := (@aer_inward_signed_centre R n m j d k kappa).
Local Notation step d := (@aer_signed_step R n m true j d k kappa).
Hypotheses (md : (0 < m <= n)%N) (jp : (2 <= j)%N) (kp : 0 < k) (ep : 0 < kappa).

(** Source for [aer_signed_induction]: blueprint sx:signed
    and pk:completion. Use the induction hypothesis
    only in the construction of the path in Section 5.
    All smaller multiplicities have the same chart
    constants and the same smallness exponent. *)
Theorem aer_signed_induction :
  (forall q, (0 < q)%N ->
    (forall d, (0 < d < q)%N -> exists C t0, interior d C t0) -> step q) ->
  forall q, (0 < q)%N -> exists C t0, interior q C t0.
Proof.
move=> supply q.
elim/ltn_ind: q=> q ih qp.
have stage := supply q qp (fun d hd => ih d (andP hd).2 (andP hd).1).
clear ih; case: q qp stage=> [|q] // qp stage.
have flat : true = false -> k = 0 by [].
destruct (@aer_signed_route R n m true j q k kappa md jp (ltW kp) flat stage)
  as [Q0 [t0 [q1 fee _ cut]]].
destruct (@aer_signed_on_chart R n m true j q.+1 k kappa Q0 t0
  (andP md).2 qp jp (ltW kp) ep q1 fee cut) as [T [_ local0]].
destruct (@aer_signed_interior R n m true j q.+1 k kappa Q0 T kp ep local0)
  as [t [late law]].
by exists Q0,t.
Qed.

(** Source for [aer_signed_induction_centre]: blueprint
    eq:in:bulksigned. Specialise the induction to
    concentric balls in the normal cylinder. *)
Corollary aer_signed_induction_centre :
  (forall q, (0 < q)%N ->
    (forall d, (0 < d < q)%N -> exists C t0, interior d C t0) -> step q) ->
  forall q, (0 < q)%N -> exists C t0, centre q C t0.
Proof.
move=> supply q qp.
have [C [t0 interior0]] := aer_signed_induction supply qp.
exists C,t0.
exact (@aer_contact_interior_signed_centre R n m true j q k kappa C t0 jp interior0).
Qed.
End SignedInduction.
