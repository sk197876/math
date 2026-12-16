(** OpenAI (2026), Proposition 4.3. The price at the
    bottom scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_separation_small_price]: blueprint
    eq:ct:group-budget-sum and eq:ct:child-contact-bound.
    The exponential gain pays for one more fixed constant
    and the prescribed power of T. *)
Lemma aer_separation_small_price (T N A : R) :
  1 <= T -> 1 <= L T -> N+1 <= L T -> 16*A <= L T ->
  A*E (-((L T)^+3)) <= pow T (-N)/16.
Proof.
move=> t1 x1 nx ax.
have tp := lt_le_trans ltr01 t1.
have xp := le_trans ler01 x1.
have large : N+1 <= (L T)^+2 := le_trans nx (ler_eXnr (ltac:(by []) : (0 < 2)%N) x1).
have bound := ler_wpM2r xp large.
have cost : 16*A <= E (L T) by have := real_exponential_tangent laws (L T); lra.
rewrite ler_pdivlMr // mulrAC [A*16]mulrC.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) cost)).
rewrite (real_power_positive_base _ tp) -(real_exponential_add laws)
  real_exponential_order [((L T)^+3)]exprSr mulNr.
by rewrite mulrDl mul1r in bound; lra.
Qed.

(** Source for [aer_separation_price_floor]: blueprint
    eq:ct:node-conclusion. The regular price covers the
    margin at every depth, including depth zero. *)
Lemma aer_separation_price_floor (C K e : R) i :
  1 <= C -> 0 <= K -> 0 <= e -> e <= aer_node_cost C K e i.
Proof.
move=> c1 kn en.
have le : 1 <= 2*C by lra.
apply: (le_trans (ler_peMl en le)); rewrite /aer_node_cost lerDl.
by rewrite mulr_ge0 // invr_ge0 exprn_ge0.
Qed.
End SeparationPrice.
