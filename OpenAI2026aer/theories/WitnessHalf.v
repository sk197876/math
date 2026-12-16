(** OpenAI (2026), Lemma 6.1. The ratio of the two masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessComparison WitnessReciprocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessHalf.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation data := (@aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0
  a I A Z dA dZ D Y H).
Hypothesis env : data.


(** Source for [aer_witness_ratio]: blueprint pk:witnesses,
    eq:pk:regular-path. This bound applies also in the
    case of a single well. *)
Lemma aer_witness_ratio (t : R) :
    path t -> 0 <= Z t/I t <= 1.
Proof.
move=> it; have ip := aer_excess_path_positive env it.
have [/andP[zn za] ai] := aer_excess_order env it.
by apply/andP; split; [exact (divr_ge0 zn (ltW ip))|rewrite ler_pdivrMr // mul1r; exact (le_trans za ai)].
Qed.

(** Source for [initial_price]: blueprint pk:witnesses,
    comparison at the initial scale. *)
Local Lemma initial_price (x y : R) :
    0 <= x -> x <= 1/16 -> y <= 1/8 -> x^+2 <= 1/2-y.
Proof. by move=> xn tiny small; rewrite expr2; nra. Qed.

(** Source for [aer_witness_half]: blueprint pk:witnesses.
    Compare Z with the envelope multiplied by
    [1/2-1/a]. The bound holds on the whole path
    preceding the traversal. *)
Theorem aer_witness_half (t : R) :
    multi -> (2 <= P)%N -> 16 <= a0 -> 0 <= K ->
    path t -> Z t/I t <= 1/2.
Proof.
move=> many power base kn /andP[low high].
pose F := fun x : R => 1/2-x^-1.
pose G := fun x : R => (x^-1)^+2.
have bound x (ix : t0 <= x <= t) : 8 <= a x.
  have it := introT andP (conj (andP ix).1 (le_trans (andP ix).2 high)).
  apply: le_trans _ (aer_excess_floor env it).
  by rewrite ler_pdivlMr ?ltr0n // -natrM.
have step : Z t-I t* F (a t) <= Z t0-I t0* F (a t0).
  apply: (@aer_witness_comparison R multi P t0 tb te a0 B K C C0 c0 Q0
    a I A Z dA dZ D Y H env t0 t F G many kn
    (le_trans (ler0n R 16) base) (lexx t0) low high)=> x ix.
  have size := bound _ ix.
  have [df range val inc] := aer_witness_reciprocal size.
  have fn : 0 <= F (a x) by exact (le_trans (sqr_ge0 _) val).
  split=> //; exact (aer_witness_error power (le_trans (ler1n R 8) size)).
have it := introT andP (conj low high).
have it0 := introT andP (conj (lexx t0) (le_trans low high)).
have i0 := aer_excess_path_positive env it0.
have ip := aer_excess_path_positive env it.
have start := bound t0 (ltac:(by rewrite lexx)).
have ap := lt_le_trans (ltr0n R 8) start.
have tiny := @aer_witness_error R P a0 power (le_trans (ler1n R 16) base).
have vs : a0^-1 <= 1/16 by rewrite mul1r (lef_pV2 (lt_le_trans (ltr0n R 16) base) (ltr0n R 16)).
have ts : (a t0)^-1 <= 1/8 by rewrite mul1r (lef_pV2 ap (ltr0n R 8)).
have init : (a0^+P)^-1 <= F (a t0).
  have pos : 0 <= a0^-1 by rewrite invr_ge0; exact (le_trans (ler0n R 16) base).
  exact (le_trans tiny (initial_price pos vs ts)).
have z0 := le_trans (aer_excess_initial env many) (ler_wpM2r (ltW i0) init).
rewrite [F _ * _]mulrC in z0.
have small : Z t <= I t* F (a t).
  rewrite -subr_le0; apply: le_trans step _; by rewrite subr_le0.
have hh : 0 <= (a t)^-1 by rewrite invr_ge0; exact (le_trans (ler0n R 8) (bound _ (introT andP (conj low (lexx t))))).
by rewrite ler_pdivrMr // mulrC; apply: le_trans small _; apply: (ler_wpM2l (ltW ip)); rewrite /F lerBlDr lerDl.
Qed.
End WitnessHalf.
