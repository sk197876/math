(** OpenAI (2026), Section 5. Splitting a finite list. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessSplitList.
Variables (R : realType) (X : metricType R) (q : nat)
  (a : 'I_q -> X) (o : 'I_q) (r : R).
Local Notation d := (fun i => mdist (a o) (a i)).
Local Notation g := (fun (j : nat) i => d i <= j%:R*r).

(** Source for [aer_excess_split_list]: blueprint ex:initialization
    and eq:ex:transition. If a list does not fit in the
    indicated ball, one of the q successive annuli is
    empty. Membership in its inner ball labels the groups. *)
Theorem aer_excess_split_list :
    0 <= r ->
    (forall i, d i <= q%:R*r) \/
    exists label : 'I_q -> bool, (forall c, exists i, label i = c) /\
      forall i j, label i != label j -> r <= mdist (a i) (a j).
Proof.
move=> rn; case: (pselect (forall i, d i <= q%:R*r))=> small; first by left.
move/existsNP: small=> [x far].
have low j : g j o by rewrite mdistxx; exact (mulr_ge0 (ler0n R j) rn).
have high j (jq : (j <= q)%N) : ~~ g j x.
  apply/negP=> le; apply: far; apply: (le_trans le).
  by apply: ler_wpM2r=> //; rewrite ler_nat.
have step j : j.+1%:R*r = j%:R*r+r by rewrite -[j.+1%:R]natr1 mulrDl mul1r.
have annulus : exists j, (j < q)%N /\ (g j.+1 \subset g j).
  case: (pselect (exists j, (j < q)%N /\ (g j.+1 \subset g j)))=> // none.
  have grow j : (j <= q)%N -> (j < #|g j|)%N.
    elim: j=> [|j ih] jq.
    - by apply/card_gt0P; exists o; exact (low _).
    have inc : g j \subset g j.+1.
      apply/fintype.subsetP=> i hi.
      change (is_true (d i <= j.+1%:R*r)); rewrite step.
      by apply: (le_trans hi); rewrite lerDl.
    have strict : g j \proper g j.+1.
      rewrite properE inc /=; apply/negP=> back; apply: none.
      by exists j.
    exact (leq_ltn_trans (ih (ltnW jq)) (proper_card strict)).
  have upper : (#|g q| <= q)%N by have := max_card (g q); rewrite card_ord.
  by have := leq_ltn_trans upper (grow q (leqnn _)); rewrite ltnn.
have [j [jq /fintype.subsetP back]] := annulus.
have sep i k : g j i -> ~~ g j k -> r <= mdist (a i) (a k).
  move=> di dk.
  have wide : ~~ g j.+1 k by apply/negP=> inside; move/negP: dk; apply; exact (back _ inside).
  rewrite -ltNge step in wide.
  by have := metric_triangle (a o) (a i) (a k); lra.
right; exists (g j); split.
- by case=> [|]; [exists o; exact (low _)|exists x; exact (negbTE (high _ (ltnW jq)))].
move=> i k.
case: (boolP (g j i))=> gi; case: (boolP (g j k))=> gk // _.
- exact (sep i k gi gk).
by rewrite metric_sym; exact (sep k i gk gi).
Qed.

(** Source for [aer_excess_split_diameter]: blueprint eq:ex:transition.
    Two occupied neighbourhoods farther apart than the
    diameter bound already force a nontrivial split. *)
Theorem aer_excess_split_diameter i k :
    0 <= r -> 2*(q%:R*r) < mdist (a i) (a k) ->
    exists label : 'I_q -> bool, (forall c, exists i, label i = c) /\
      forall i j, label i != label j -> r <= mdist (a i) (a j).
Proof.
move=> rn far; case: (aer_excess_split_list rn)=> // close.
have tri := metric_triangle (a i) (a o) (a k).
by rewrite (metric_sym (a i) (a o)) in tri; have := close i; have := close k; lra.
Qed.
End ExcessSplitList.
