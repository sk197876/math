(** OpenAI (2026), proof of Proposition 4.3.
    Absorption of the charging constant at one node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Discount.
Variable R : realType.

(** Source for [aer_contact_discount]: blueprint eq:ct:node-conclusion.
    The parameter A bounds the number of bins divided by T.
    The three remaining constants account for the covering
    estimate, the child estimate and the mass of the node. *)
Lemma aer_contact_discount (A D C0 C1 : R) :
    0 <= A -> 0 < D -> 0 <= C0 -> 0 <= C1 ->
    forall H : R, 0 <= H ->
    exists L : R, 0 < L /\ forall J : R, L <= J ->
      224 <= J /\ H <= J /\
      forall p B v : R, 0 <= p -> 0 <= B -> v <= C1*B ->
        D*(C0 * p)*((1+2*A)*(J^+13)^-1)*v <= p*B/2.
Proof.
move=> ap dp c0 c1 h hp.
pose q := 2*D*C0*(1+2*A)*C1.
have up : 0 <= 1+2*A by lra.
have qp : 0 <= q.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2)
    (ltW dp)) c0) up) c1).
exists (224+h+q); split; first by lra.
move=> J large; split; first by lra.
split; first by lra.
move=> p B v pp bp le.
have j1 : 1 <= J by lra.
have jp := lt_le_trans ltr01 j1.
have high : J <= J^+13.
  rewrite -[leLHS]expr1.
  exact (ler_weXn2l j1 (ltac:(by []) : (1 <= 13)%N)).
have small : q/J^+13 <= 1 by rewrite ler_pdivrMr ?exprn_gt0 // mul1r; lra.
have inv : 0 <= (J^+13)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have pos := mulr_ge0 (mulr_ge0 (ltW dp) (mulr_ge0 c0 pp)) (mulr_ge0 up inv).
apply: (le_trans (ler_wpM2l pos le)).
have eq : D*(C0 * p)*((1+2*A)*(J^+13)^-1)*(C1*B) = p*B/2*(q/J^+13).
  by rewrite /q; field; rewrite ?(gt_eqF jp) ?(gt_eqF (exprn_gt0 13 jp)).
rewrite eq -[leRHS]mulr1.
exact (ler_wpM2l (divr_ge0 (mulr_ge0 pp bp) (ler0n R 2)) small).
Qed.
End Discount.
