(** OpenAI (2026), Lemma 6.1. Comparison along a traversal. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessComparison.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_sign]: blueprint pk:witnesses,
    eq:pk:source-transition. At a reset the derivative of
    the mass is at least that of Z. On a free interval
    the envelope has positive derivative. *)
Lemma aer_witness_sign (z d I f p : R) :
    0 < I -> 0 <= p -> 0 <= f-p <= 1 ->
    (z <= d \/ 0 <= d) -> z <= p* I ->
    z-((f-p)* d+2* p* I) <= 0.
Proof.
move=> ip pn /andP[lo hi] cases top.
have nonneg := mulr_ge0 pn (ltW ip).
case: cases=> h; last by have := mulr_ge0 lo h; nra.
have step := ler_wpM2l lo h.
have bound := ler_wpM2l (ltac:(by rewrite subr_ge0) : 0 <= 1-(f-p)) top.
by have := mulr_ge0 lo nonneg; nra.
Qed.

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation data := (@aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0
  a I A Z dA dZ D Y H).
Hypothesis env : data.


(** Source for [aer_witness_comparison]: blueprint pk:witnesses
    and eq:pk:time-identity. A comparison along the path
    replaces the integration over the reset times. *)
Theorem aer_witness_comparison (u v : R) (F G : R -> R) :
    multi -> 0 <= K -> 0 <= a0 -> t0 <= u -> u <= v -> v <= te ->
    (forall x, u <= x <= v ->
      [ /\ diff F (a x) (G (a x)),
        ((a x)^+P)^-1 <= G (a x),
        0 <= F (a x)-G (a x) <= 1,
        0 <= F (a x) &
        forall y, a x <= y -> F y-F (a x) <= F (a x)*(y-a x) ]) ->
    Z v-I v* F (a v) <= Z u-I u* F (a u).
Proof.
move=> many kn a0n low uv high bounds.
have sub x (hx : u <= x <= v) : path x.
  by apply/andP; split; [exact (le_trans low (andP hx).1)|exact (le_trans (andP hx).2 high)].
pose f := fun t : line => (Z t-I t* F (a t) : line).
apply: (@aer_excess_upper_support R u v f uv).
- move=> t it; have st := sub _ it.
  have [df _ _ _ _] := bounds _ it.
  apply: cvgB; first exact (real_derivative_continuous_at (aer_excess_second env st)).
  apply: cvgM; first exact (aer_excess_value_continuous env st).
  exact (@continuous_comp line line line a F t (aer_excess_level_continuous env st)
    (real_derivative_continuous_at df)).
move=> t /andP[ut tv].
have it := introT andP (conj ut (ltW tv)).
have st := sub _ it.
have [df level range fn _] := bounds _ it.
have [g [d [r [rp same dg which near]]]] := aer_excess_path_tangent env st.
have ip := aer_excess_path_positive env st.
have gp : 0 < g t by rewrite same.
have eqn : a t = 2* t-L (g t) by rewrite same; exact (aer_excess_path_level env st).
have der : diff F (2* t-L (g t)) (G (a t)) by rewrite -eqn.
have dm := aer_witness_differential gp dg (aer_excess_second env st) der.
rewrite -eqn same in dm.
exists (dZ t-((F (a t)-G (a t))* d+2* G (a t)* I t)); split.
- have pn : 0 <= G (a t).
    apply: le_trans level; rewrite invr_ge0; apply: exprn_ge0.
    exact (le_trans (divr_ge0 a0n (ler0n R 2)) (aer_excess_floor env st)).
  apply: (aer_witness_sign ip pn range).
  + case: which=> [[_ ->]|[_ ->]].
    * left; exact (aer_excess_margin env st).
    * right; exact (mulr_ge0 kn (ltW ip)).
  exact (le_trans (aer_excess_previous env many st) (ler_wpM2r (ltW ip) level)).
exists (fun x => Z x-g x* F (2* x-L (g x))),r; split=> //.
- by rewrite /f -eqn same.
move=> x /andP[tx xv] xr.
have ix := introT andP (conj (le_trans ut (ltW tx)) xv).
have sx := sub _ ix.
have small := near _ sx (ltac:(by rewrite gtr0_norm ?subr_gt0)).
have [_ _ _ pos inc] := bounds _ ix.
rewrite (aer_excess_path_level env sx) in pos inc.
rewrite /f lerD2l lerN2 (aer_excess_path_level env sx).
exact (aer_witness_order small pos inc).
Qed.
End WitnessComparison.
