(** OpenAI (2026), Propositions 7.3 and 7.4.
    Comparison of the curvature bound at a failure with its height scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurvaturePower.
Variable R : realType.

(** Source for [aer_witness_power]: blueprint ce:weights,
    between eq:ce:payingheight and eq:ce:pointwisecurvature.
    Higher powers of a witness scale are smaller. *)
Lemma aer_witness_power (x : R) (i j : nat) :
  0 <= x <= 1 -> (i <= j)%N -> x^+j <= x^+i.
Proof.
move=> /andP[x0 x1] ij.
by rewrite -[j](subnK ij) exprD ler_piMl ?exprn_ge0 // exprn_ile1.
Qed.

(** Source for [aer_curvature_power]: blueprint ce:center,
    eq:ce:geometry, and ce:weights, eq:ce:curvature. Choose the
    freely prescribed order J in Proposition 7.3 at least m.
    The extra powers of ell absorb the mass of one inward ball. *)
Lemma aer_curvature_power (m h : nat) (ell a b C : R) :
  (m+4 <= h)%N -> 0 < ell <= 1 -> 0 <= a -> 0 <= b -> 0 <= C ->
  a+b <= C*ell^+(2*h-4) ->
  a+b <= C*ell^+h /\ a^+2+b^+2 <= C^+2*(ell^+h)^+2*ell^+m.
Proof.
move=> order /andP[ep e1] a0 b0 c0 small.
have e0 := ltW ep.
have e : 0 <= ell <= 1 by rewrite e0 e1.
have h4 := leq_trans (leq_addl m 4) order.
have hm : (m <= h-4)%N by rewrite -(leq_add2r 4) subnK.
have scale : ell^+(2*h-4) = ell^+h*ell^+(h-4).
  by rewrite mul2n -addnn -addnBA // exprD.
rewrite scale in small.
have bound := le_trans small (ler_wpM2l c0
  (ler_wpM2l (exprn_ge0 h e0) (aer_witness_power e hm))).
rewrite mulrA in bound.
have n := mulr_ge0 c0 (exprn_ge0 h e0).
split; first exact (le_trans bound (ler_piMr n (exprn_ile1 m e0 e1))).
have pos := addr_ge0 a0 b0.
have diag : a^+2+b^+2 <= (a+b)^+2.
  have ab := mulr_ge0 a0 b0; by nra.
apply: (le_trans diag (le_trans (lerXn2r 2 pos (le_trans pos bound) bound) _)).
rewrite exprMn [in leLHS]exprMn.
apply: ler_wpM2l; first by rewrite mulr_ge0 ?sqr_ge0.
by rewrite expr2 ler_piMl ?exprn_ge0 // exprn_ile1.
Qed.

End CurvaturePower.
