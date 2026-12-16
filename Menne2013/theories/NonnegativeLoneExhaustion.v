(** Menne (2013), Lemma 3.6, p. 725. Apply the Lp exhaustion
    used in Theorem 3.4 to the actual nonnegative L1 moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Menne2013 Require Import InteriorLpExhaustion NonnegativeMomentRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NonnegativeLoneExhaustion.
Variables (R : realType) (T : choiceType).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Lemma menne_3_6_nonnegative_lone_exhaustion (A : nat -> set T) (f : T -> R) a b :
  (forall x, 0 <= f x) -> I mu f a ->
  (forall n, measure_measurable mu (A n)) ->
  measure_almost_everywhere mu [set x | exists N, forall n, (N <= n)%N -> A n x] ->
  (forall n, exists c, I (measure_restrict mu (A n)) f c /\ c <= b) ->
  a <= b.
Proof.
move=> hF ha hA hCov hBnd.
have [hL hEq] := @menne_3_6_nonnegative_integral_lone R T mu hm f a hF ha.
have hEach n : total_scalar_lp (measure_restrict mu (A n)) (1:R)%:E f /\
  finite_total_scalar_lp_norm (measure_restrict mu (A n)) (1:R)%:E f <= b.
  have [c [hc hcb]] := hBnd n.
  have [hLn hNn] := @menne_3_6_nonnegative_integral_lone R T _ (measure_restrict_is_measure hm (A n)) f c hF hc.
  by split=> //; rewrite hNn.
have hUpper e : 0 < e -> exists N, forall n, (N <= n)%N ->
    finite_total_scalar_lp_norm (measure_restrict mu (A n)) (1:R)%:E f <= b+e.
  move=> he; exists 0%N=> n _.
  apply: le_trans (hEach n).2 _.
  by rewrite lerDl (ltW he).
have [_ hLe] := @menne_3_4_lp_exhaustion R T mu hm 1 A f b (lexx _) hA hL.2.1 hCov
  (fun n => (hEach n).1) hUpper.
by rewrite hEq in hLe.
Qed.
End NonnegativeLoneExhaustion.
