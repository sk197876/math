(** OpenAI (2026), Lemma 6.1. Intervals without witnesses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessFlux WitnessSigns WitnessPenalty WitnessIncrease WitnessHalf.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [witness_price_reset] and [witness_price_free]:
    blueprint eq:pk:source-transition. These estimates put
    the two cases on the same scale. *)
Local Lemma witness_price_reset (R : realType) (b : R) :
  b <= 1/8 -> -8 <= -(8*b).
Proof. by move=> le; lra. Qed.

Local Lemma witness_price_free (R : realType) (b : R) :
  0 <= b -> b <= 2*(128*b).
Proof. by move=> bn; lra. Qed.

(** Source for [witness_single_width]: blueprint eq:pk:single-witness.
    The ratio is nonnegative and at most one. *)
Local Lemma witness_single_width (R : realType) (a b x y : R) :
  1 < b-a -> y+1*b <= x+1*a -> x <= 1 -> 0 <= y -> False.
Proof. by move=> width step top bottom; lra. Qed.

Section WitnessDrop.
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

Variable theta : R.
Hypothesis rates : aer_witness_rates P a0 B K C0 c0 Q0 theta.
Local Notation hit t := (aer_witness_flux multi C0 theta (I t) (D t) (H t)).
Local Notation W t := (Z t/I t).

(** Source for [aer_witness_single]: blueprint eq:pk:single-witness.
    A traversal of width greater than one contains a witness.
    No bound for the length of the time interval is used. *)
Theorem aer_witness_single u v :
    multi = false -> tb <= u -> u <= v -> v <= te -> 1 < a v-a u ->
    exists t, u <= t <= v /\ hit t.
Proof.
move=> one low uv high width; apply: contrapT=> none.
have [power base size growth scalar cp large tp log0] := rates.
have su := aer_witness_band_path env (introT andP (conj low (le_trans uv high))).
have sv := aer_witness_band_path env (introT andP (conj (le_trans low uv) high)).
have step : W v+1* a v <= W u+1* a u.
  apply: (@aer_witness_penalty R multi P t0 tb te a0 B K C C0 c0 Q0
    a I A Z dA dZ D Y H env u v 1 ler01 (andP su).1 uv high).
  move=> t d /andP[ut tv] which.
  have it := introT andP (conj (le_trans low ut) (le_trans (ltW tv) high)).
  have miss : ~ hit t by move=> hit0; apply: none; exists t; split=> //; rewrite ut ltW.
  have st := aer_witness_band_path env it.
  have ip := aer_excess_path_positive env st.
  have wn := (andP (aer_witness_ratio env st)).1.
  case: which=> [[reset ->]|[_ ->]].
  - have [[src horiz]|[bad _]] := aer_witness_reset env rates it reset miss.
    + exact (aer_witness_one_sign ip wn src horiz).
    by rewrite one in bad.
  apply: (aer_witness_free_sign ip wn ler01 growth).
  have [dn yn _] := aer_excess_components env it.
  have ai := (aer_excess_order env st).2.
  have qp := le_trans (mulr_ge0 (ler0n R 20) (le_trans ler01 scalar)) large.
  apply: le_trans (aer_excess_source env it) _.
  rewrite !lerBlDr mulr1.
  exact (ler_wpDr dn (ler_wpDr (mulr_ge0 qp yn) (ler_wpM2l (ler0n R 2) ai))).
have top := (andP (aer_witness_ratio env su)).2.
have bottom := (andP (aer_witness_ratio env sv)).1.
exact (witness_single_width width step top bottom).
Qed.

(** Source for [aer_witness_multiple]: blueprint eq:pk:multi-witness
    and eq:pk:source-transition. In the absence of a witness
    the decrease in the ratio pays for the increase in level. *)
Theorem aer_witness_multiple u v :
    multi -> tb <= u -> u <= v -> v <= te ->
    (forall t, u <= t <= v -> ~ hit t) ->
    W v+(128/B)*(a v-a u) <= W u.
Proof.
move=> many low uv high none.
have [power base size growth scalar cp large tp log0] := rates.
have kn := le_trans (ler0n R 4) growth.
have b16 : 16 <= B by lra.
have bp := lt_le_trans (ltr0n R 16) b16.
have price := aer_witness_price size.
have su := aer_witness_band_path env (introT andP (conj low (le_trans uv high))).
rewrite mulrBr addrA lerBlDr.
apply: (@aer_witness_penalty R multi P t0 tb te a0 B K C C0 c0 Q0
    a I A Z dA dZ D Y H env u v (128/B) (andP price).1 (andP su).1 uv high).
move=> t d /andP[ut tv] which.
have it := introT andP (conj (le_trans low ut) (le_trans (ltW tv) high)).
have st := aer_witness_band_path env it.
have ip := aer_excess_path_positive env st.
have wn := (andP (aer_witness_ratio env st)).1.
case: which=> [[reset ->]|[_ ->]].
- have wh := aer_witness_half env many power base kn st.
  apply: (aer_witness_many_sign ip (introT andP (conj wn wh)) price _ (aer_excess_margin env st)).
  have [[src _]|[_ src]] := aer_witness_reset env rates it reset
    (none t (introT andP (conj ut (ltW tv)))); last exact src.
  apply: le_trans src _; apply: (ler_wpM2r (ltW ip)).
  exact (witness_price_reset (andP price).2).
apply: (aer_witness_free_sign ip wn (andP price).1 growth).
have [err _] := aer_witness_band_error power b16 (andP (aer_excess_traversal env it)).1 ip.
apply: le_trans (le_trans (aer_excess_previous env many st) err) _.
rewrite [I t * _]mulrC; apply: (ler_wpM2r (ltW ip)).
have bn : 0 <= B^-1 by rewrite invr_ge0; exact (ltW bp).
exact (witness_price_free bn).
Qed.
End WitnessDrop.
