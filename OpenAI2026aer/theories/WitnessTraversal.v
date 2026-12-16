(** OpenAI (2026), Lemma 6.1. Selection in one traversal. *)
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
  ExcessSupport ExcessComparison WitnessFlux WitnessChain WitnessSelection WitnessHalf WitnessIncrease WitnessDrop.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessTraversal.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation diff := (@has_real_curve_derivative R).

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
Local Notation W t := (Z t/I t).

Local Notation M := (fun t => if multi then W t else (0:R)).

(** Source for [aer_witness_traversal]: blueprint pk:witnesses,
    eq:pk:level-spacing. Apply the interval selection with
    a zero balance in the single-well case. *)
Theorem aer_witness_traversal (k : nat) (r : R) :
    1 < r -> B+2+k%:R*(2* r) <= 2* B-2 ->
    exists (n : nat) T,
      @aer_witness_chain R a (fun t => hit t) te r tb (B+2) (2* B-2) n T /\
      (k%:R-n%:R)*(128/B* r) <= 1+k%:R*(3/B).
Proof.
move=> rp room.
have [power base size growth scalar cp large tp log0] := rates.
have b16 : 16 <= B by lra.
have bp : 0 < B by lra.
have kn : 0 <= K by lra.
have [at0 at1] := aer_excess_levels env.
have iv := ltW (andP (aer_excess_times env)).2.
have bound t (it : band t) : 0 <= M t <= 1.
  have h := aer_witness_ratio env (aer_witness_band_path env it).
  by case: ifP=> // _; rewrite lexx ler01.
have up x y (lo : tb <= x) (le : x <= y) (hi : y <= te) :
    M y <= M x+3/B.
  case: ifP=> [many|_].
  - exact (aer_witness_increase env many power base kn b16 lo le hi).
  by rewrite lerDl divr_ge0 ?ler0n ?ltW.
have down x y (lo : tb <= x) (le : x <= y) (hi : y <= te)
    (wide : a y-a x = r) (none : forall t, x <= t <= y -> ~ hit t) :
    M y+128/B* r <= M x.
  case: ifP=> [many|one].
  - by rewrite -wide; exact (aer_witness_multiple env rates many lo le hi none).
  have [t [it good]] := aer_witness_single env rates one lo le hi (ltac:(by rewrite wide)).
  by case: (none t it good).
have init : band tb by rewrite lexx.
have [n [T [chain count]]] := @aer_witness_selection R a M (fun t => hit t)
  tb te (2* B-2) r (3/B) (128/B* r) (lt_trans ltr01 rp) (ltac:(by rewrite at1 lerBlDr lerDl ler0n))
  (fun t it => aer_excess_level_continuous env (aer_witness_band_path env it))
  (fun t it => (andP (bound t it)).1) up down k tb (B+2) init
  (ltac:(by rewrite at0 lerDl ler0n)) room.
exists n,T; split=> //.
exact (le_trans count (lerD (andP (bound tb init)).2 (lexx _))).
Qed.
End WitnessTraversal.
