(** OpenAI (2026), Corollary 2.8. Successive comparison of
    configurations on concentric dilations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom GeometricPowerBounds.
From OpenAI2026aer Require Import NormalList ListMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationMatching.
Variables (R : realType) (j q : nat).
Local Notation listQ := ('I_q -> R_n R j)%type.
Variable t0 : R.
Local Notation admissible t := (1 <= t <= t0).
Variables (cfg : R -> listQ -> Prop) (e : R -> R).
Hypotheses (reach : forall t, admissible t -> exists u, cfg t u)
  (en : forall t, admissible t -> 0 <= e t)
  (asc : forall t, admissible t -> e 1 <= e t)
  (step : forall t, admissible t -> 2 < t -> 2*e (t/2) <= e t)
  (pair : forall t w, admissible t -> admissible w -> t <= w -> w <= 2*t ->
    forall u v, cfg t u -> cfg w v -> aer_matches u v (e t + e w)).
Variable u : listQ.
Hypothesis root : cfg 1 u.

(** Source for [aer_dilation_matching]: blueprint eq:lt:polynomial-dilation.
    Divide by two until the remaining ratio lies in the interval
    from one to two. The sum of the increments is bounded by
    four times the final width. *)
Theorem aer_dilation_matching (t : R) (v : listQ) :
  admissible t -> cfg t v -> aer_matches u v (4*e t).
Proof.
have [i hi] := geometric_powers_unbounded t (ltac:(by rewrite ltr1n) : 1 < (2:R)).
elim: i t v hi=> [|i ih] t v hi ht hv.
- rewrite expr0 in hi; by move: hi; rewrite ltNge (andP ht).1.
have nn := @en t ht.
have /andP[t1 max0] := ht.
case: (leP t 2)=> bound.
- have first : admissible (1:R) by rewrite lexx (le_trans t1 max0).
  have le : t <= 2*1 by rewrite mulr1.
  apply: (aer_matches_mono (@pair 1 t first ht t1 le u v root hv)).
  have low := @asc t ht; by lra.
have hp : 0 < (2:R) by rewrite ltr0n.
have lower : 1 <= t/2 by rewrite ler_pdivlMr // mul1r ltW.
have less : t/2 <= t by rewrite ler_pdivrMr //; apply: ler_peMr; [lra|rewrite ler1n].
have ok : admissible (t/2) by apply/andP; split=> //; exact (le_trans less max0).
have prior : t/2 < 2^+i by rewrite ltr_pdivrMr // -exprSr.
have twice : t <= 2*(t/2) by rewrite [2*_]mulrC divfK ?gt_eqF.
have [w hw] := @reach _ ok.
have match0 := ih _ w prior ok hw.
have match1 := @pair _ _ ok ht less twice w v hw hv.
apply: (aer_matches_mono (aer_matches_comp match0 match1)).
have half := @step _ ht bound; by lra.
Qed.
End DilationMatching.
