(** OpenAI (2026), Section 5. Choosing the initial wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing ExcessSplitList.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.



Section ExcessInitialWells.
Variables (R : realType) (X : metricType R) (q : nat)
  (a b : 'I_q -> X) (o : 'I_q) (r m : R).
Local Notation labels := (exists label : 'I_q -> bool,
  (forall c, exists i, label i = c) /\
  forall i j, label i != label j -> r <= mdist (b i) (b j)).

(** Source for [aer_excess_initial_wells]: blueprint ex:initialization.
    Take distinct entries of the inner list in the
    separated case. Otherwise a single one of its
    entries serves as the common well. *)
Theorem aer_excess_initial_wells :
    0 <= r ->
    (forall i, exists j, mdist (b i) (a j) <= m) ->
    exists W : seq X, [ /\ uniq W, (0 < size W <= q)%N,
      forall w, w \in W -> exists i, w = a i,
      forall i, exists w, w \in W /\ mdist (b i) w <= q%:R*r+m &
      (1 < size W)%N -> labels ].
Proof.
move=> rn hit.
case: (@aer_excess_split_list R X q b o r rn)=> [near0|groups].
- have [k close] := hit o.
  exists [:: a k]; split=> //.
  - by rewrite /=; exact (leq_ltn_trans (leq0n _) (ltn_ord o)).
  - by move=> w; rewrite in_cons in_nil orbF=> /eqP ->; exists k.
  move=> i; exists (a k); split; first by rewrite mem_head.
  apply: (le_trans (metric_triangle (b i) (b o) (a k))).
  by rewrite (metric_sym (b i) (b o)); exact (lerD (near0 i) close).
pose s := [seq a i | i <- enum 'I_q].
pose W := undup s.
have mem i : a i \in W by rewrite /W mem_undup; apply/mapP; exists i=> //; rewrite mem_enum.
have pos : (0 < size W)%N by have := mem o; clear mem; case: W.
have size0 : (size W <= q)%N.
  by apply: (leq_trans (size_undup s)); rewrite /s size_map -cardE card_ord.
exists W; split; first exact (undup_uniq s).
- exact (introT andP (conj pos size0)).
- by move=> w; rewrite /W mem_undup=> /mapP[i _ ->]; exists i.
- move=> i; have [j close] := hit i.
  exists (a j); split; first exact (mem j).
  by apply: (le_trans close); rewrite lerDr; exact (mulr_ge0 (ler0n R q) rn).
by move=> _.
Qed.
End ExcessInitialWells.
