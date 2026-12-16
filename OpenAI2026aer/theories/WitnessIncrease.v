(** OpenAI (2026), Lemma 6.1. Increase between successive intervals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessComparison WitnessLinear WitnessHalf.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessIncrease.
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


(** Source for [aer_witness_band_path]: blueprint ex:bands.
    The preceding path contains the whole traversal. *)
Lemma aer_witness_band_path t : band t -> path t.
Proof.
move=> /andP[lo hi].
by rewrite hi andbT; exact (le_trans (andP (aer_excess_times env)).1 lo).
Qed.

(** Source for [aer_witness_increase]: blueprint pk:witnesses
    and eq:pk:source-transition. Control the increase of
    the ratio over any interval in the traversal. *)
Theorem aer_witness_increase (u v : R) :
    multi -> (2 <= P)%N -> 16 <= a0 -> 0 <= K -> 16 <= B ->
    tb <= u -> u <= v -> v <= te ->
    Z v/I v <= Z u/I u+3/B.
Proof.
move=> many power base kn size low uv high.
have iu := introT andP (conj low (le_trans uv high)).
have iv := introT andP (conj (le_trans low uv) high).
have su := aer_witness_band_path iu.
have sv := aer_witness_band_path iv.
have up := aer_excess_path_positive env su.
have vp := aer_excess_path_positive env sv.
pose w := Z u/I u.
have range : 0 <= w <= 1/2.
  by apply/andP; split; [exact (andP (aer_witness_ratio env su)).1|
    exact (aer_witness_half env many power base kn su)].
pose e := (B^-1)^+2.
pose F := fun x => w+e*(x+2).
have bound x (ix : band x) := @aer_witness_linear R w B (a x) P power size
  (aer_excess_traversal env ix) range.
have step : Z v-I v* F (a v) <= Z u-I u* F (a u).
  apply: (@aer_witness_comparison R multi P t0 tb te a0 B K C C0 c0 Q0
    a I A Z dA dZ D Y H env u v F (fun _ => e)
    many kn (ltac:(by lra)) (andP su).1 uv high)=> x /andP[ux xv].
  have [df tiny val level inc] := bound x
    (introT andP (conj (le_trans low ux) (le_trans xv high))).
  split=> //; exact (le_trans (andP range).1 (andP level).1).
have [_ _ _ wu _] := bound u iu.
have [_ _ _ wv _] := bound v iv.
have start : Z u <= I u* F (a u).
  rewrite mulrC -ler_pdivrMr //; exact (andP wu).1.
rewrite ler_pdivrMr // mulrC.
have finish : I v* F (a v) <= I v*(w+3/B) := ler_wpM2l (ltW vp) (andP wv).2.
change (Z v <= I v*(w+3/B)).
by lra.
Qed.
End WitnessIncrease.
