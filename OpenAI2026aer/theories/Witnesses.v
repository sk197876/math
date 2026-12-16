(** OpenAI (2026), Lemma 6.1. Ordered witness scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower
  RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessChain WitnessTraversal WitnessFlux WitnessIncrease WitnessSize WitnessCount WitnessThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Witnesses.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_scales]: blueprint pk:witnesses,
    eq:pk:level-spacing, eq:pk:multi-witness and eq:pk:single-witness.
    Time is the logarithm of the scale. The three Gaussian
    averages have the common factor s squared. *)
Definition aer_witness_scales (multi : bool) (tb te B C theta eps : R)
    (a I D H : R -> R) :=
  exists (n : nat) (T : nat -> R),
    [ /\ pow B (1/2)/8 <= n%:R,
        (forall i, (i < n)%N ->
          let t := T i in
          [ /\ tb <= t <= te, B+1 < a t < 2* B-1,
            (if multi then (10* C)^-1 else pow B (-eps))* I t <= D t &
            multi -> H t <= theta* I t ]) &
        forall i j, (i < j)%N -> (j < n)%N ->
          T i < T j /\ pow B (1/3) <= a (T j)-a (T i) ].

(** Source for [aer_lemma_6_1]: OpenAI (2026), Lemma 6.1,
    blueprint pk:witnesses. The comparison with a supporting
    function gives the estimate on an entire traversal. This
    avoids choosing a differentiability point on a level set. *)
Theorem aer_lemma_6_1 (C0 c0 theta eps : R) :
    1 <= C0 -> 0 < c0 -> 0 < theta -> 0 < eps ->
    exists b : R, 4096 <= b /\
    forall multi P t0 tb te a0 B K C Q0 a I A Z dA dZ D Y H,
      (2 <= P)%N -> 16 <= a0 -> b <= B -> 4 <= K -> 20* C0 <= Q0 ->
      @aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0 a I A Z dA dZ D Y H ->
      aer_witness_scales multi tb te B C0 theta eps a I D H.
Proof.
move=> c1 cp tp ep.
have [b [b4 threshold]] := aer_witness_threshold c1 cp tp ep.
exists b; split=> // multi P t0 tb te a0 B K C Q0 a I A Z dA dZ D Y H
  power base large growth price env.
have size := le_trans b4 large.
have [log0 lower] := threshold _ large.
have bw : (1024:R) <= 4096 by rewrite ler_nat.
have rates : aer_witness_rates P a0 B K C0 c0 Q0 theta.
  constructor.
  - exact power.
  - exact base.
  - exact (le_trans bw size).
  - exact growth.
  - exact c1.
  - exact cp.
  - exact price.
  - exact tp.
  exact log0.
pose r := pow B (1/2)/4.
have [low sq spacing] := aer_witness_roots size.
have rp : 1 < r := lt_le_trans (ltac:(by rewrite ltr1n) : (1:R) < 16) low.
have [k choice] := aer_witness_number (ltW rp).
have room := aer_witness_room low sq (andP choice).2.
have [n [T [[levels order] budget]]] :=
  @aer_witness_traversal R multi P t0 tb te a0 B K C C0 c0 Q0
    a I A Z dA dZ D Y H env theta rates k r rp room.
have count := aer_witness_count low sq choice (lexx 1) budget.
exists n,T; split.
- by rewrite (_ : pow B (1/2)/8 = r/2); [exact count|rewrite /r; field].
- move=> i hi t.
  have [it /andP[lo top] [flux transition]] := levels i hi.
  split=> //.
  + rewrite /t; apply/andP; split.
    * by apply: lt_le_trans _ lo; rewrite ltrD2l ltr1n.
    by apply: le_lt_trans top _; rewrite ltrD2l ltrN2 ltr1n.
  case: ifP=> // _.
  have ip := aer_excess_path_positive env (aer_witness_band_path env it).
  exact (le_trans (ler_wpM2r (ltW ip) lower) flux).
move=> i j ij jn.
have [le gap] := order _ _ ij jn.
split=> //; apply: le_trans spacing _; by rewrite lerBrDl.
Qed.
End Witnesses.
