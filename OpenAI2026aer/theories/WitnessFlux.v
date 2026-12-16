(** OpenAI (2026), Lemma 6.1. A lower bound for the tilt at a reset. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessReset WitnessSigns WitnessIncrease.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessFlux.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_flux]: blueprint eq:pk:multi-witness
    and eq:pk:single-witness. The variables include the factor
    s squared. We obtain the same lower bound in both cases. *)
Definition aer_witness_flux (multi : bool) (C theta I D H : R) :=
  (10* C)^-1* I <= D /\ (multi -> H <= theta* I).

(** Source for [aer_witness_rates]: blueprint pk:witnesses,
    eq:pk:weighted-scalar and eq:pk:source-transition.
    The band has to be chosen after the transition
    tolerance and the constants in the two estimates. *)
Record aer_witness_rates (P : nat) (a0 B K C c Q theta : R) : Prop := {
  aer_witness_error_exponent : (2 <= P)%N;
  aer_witness_base : 16 <= a0;
  aer_witness_large : 1024 <= B;
  aer_witness_growth : 4 <= K;
  aer_witness_scalar : 1 <= C;
  aer_witness_transition_price : 0 < c;
  aer_witness_charge : 20* C <= Q;
  aer_witness_tolerance : 0 < theta;
  aer_witness_logarithm : 2050 <= c*(L B)^+2* theta
}.

(** Source for [aer_witness_price]: blueprint pk:witnesses,
    eq:pk:source-transition. *)
Lemma aer_witness_price (B : R) : 1024 <= B -> 0 <= 128/B <= 1/8.
Proof.
move=> size; have bp : 0 < B by lra.
by apply/andP; split; [rewrite divr_ge0 ?ler0n ?ltW|rewrite ler_pdivrMr //; lra].
Qed.

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation data := (@aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0
  a I A Z dA dZ D Y H).
Hypothesis env : data.

Variable theta : R.
Hypothesis rates : aer_witness_rates P a0 B K C0 c0 Q0 theta.
Local Notation hit t := (aer_witness_flux multi C0 theta (I t) (D t) (H t)).

(** Source for [aer_witness_reset]: blueprint pk:witnesses,
    eq:pk:weighted-scalar. The alternatives concern the
    tilt and the enlarged transition region. *)
Lemma aer_witness_reset t :
    band t -> I t = A t -> ~ hit t ->
    (dZ t <= -8* I t /\ I t <= dA t) \/
      (multi /\ dZ t <= -(8*(128/B))* I t).
Proof.
move=> it reset miss.
have [power base size growth scalar cp large tp high] := rates.
have b16 : 16 <= B by lra.
have st := aer_witness_band_path env it.
have ip := aer_excess_path_positive env st.
have step := aer_excess_traversal env it.
have [err thin] := aer_witness_band_error power b16 (andP step).1 ip.
case: (leP ((10* C0)^-1* I t) (D t))=> [lo|lo]; last first.
  have [dn yn _] := aer_excess_components env it.
  have bound := aer_excess_scalar env it.
  have src := aer_excess_source env it.
  have horiz := aer_excess_horizontal env it.
  rewrite -reset in bound src horiz.
  left; exact (aer_witness_defect ip dn yn scalar large
    (le_trans err thin) bound src horiz (ltW lo)).
have many : multi.
  by apply/negP=> none; apply: miss; split.
have loss : theta* I t <= H t.
  rewrite leNgt; apply/negP=> small; apply: miss; split=> // _; exact (ltW small).
right; split=> //.
exact (aer_witness_transition b16 step cp tp high ip err
  (aer_excess_transition env many it) loss).
Qed.
End WitnessFlux.
