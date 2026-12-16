(** OpenAI (2026), Lemma 6.1. Decrease on intervals without witnesses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison ContactRegularDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessPenalty.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_penalty_derivative]: blueprint
    pk:witnesses, eq:pk:regular-path. Add a positive
    multiple of the level to the ratio. *)
Lemma aer_witness_penalty_derivative (Z g : R -> R) (t d z b : R) :
    0 < g t -> diff g t d -> diff Z t z ->
    diff (fun u => Z u/g u+b*(2* u-L (g u))) t
      ((z+2* b* g t-(Z t/g t+b)* d)/g t).
Proof.
move=> gp dg dz.
have di := real_curve_derivative_compose dg
  (real_curve_reciprocal_actual_derivative (lt0r_neq0 gp)).
have der := aer_contact_derivative_add (real_curve_derivative_product dz di)
  (real_curve_derivative_scale b (aer_excess_level_derivative gp dg)).
have eqn : z*(g t)^-1+Z t*(d*(-((g t)^-1)^+2))+b*(2-d/g t)
    = (z+2* b* g t-(Z t/g t+b)* d)/g t.
  rewrite !expr2; field; exact (lt0r_neq0 gp).
by rewrite eqn in der.
Qed.

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation data := (@aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0
  a I A Z dA dZ D Y H).
Hypothesis env : data.


(** Source for [aer_witness_penalty]: blueprint pk:witnesses,
    eq:pk:time-identity. The same lower support for the
    envelope gives an upper support for the ratio and
    for the level. *)
Theorem aer_witness_penalty (u v b : R) :
    0 <= b -> t0 <= u -> u <= v -> v <= te ->
    (forall t d, u <= t < v ->
      (I t = A t /\ d = dA t) \/ (I t != A t /\ d = K* I t) ->
      dZ t+2* b* I t <= (Z t/I t+b)* d) ->
    Z v/I v+b* a v <= Z u/I u+b* a u.
Proof.
move=> bn low uv high bounds.
have sub x (hx : u <= x <= v) : path x.
  by apply/andP; split; [exact (le_trans low (andP hx).1)|exact (le_trans (andP hx).2 high)].
pose f := fun t : line => (Z t/I t+b* a t : line).
apply: (@aer_excess_upper_support R u v f uv).
- move=> t it; have st := sub _ it.
  apply: cvgD; last by apply: cvgM; [exact: cvg_cst|exact (aer_excess_level_continuous env st)].
  apply: cvgM; first exact (real_derivative_continuous_at (aer_excess_second env st)).
  by apply: cvgV; [exact (lt0r_neq0 (aer_excess_path_positive env st))|
    exact (aer_excess_value_continuous env st)].
move=> t it.
have [ut tv] := andP it.
have st := sub _ (introT andP (conj ut (ltW tv))).
have [g [d [r [rp same dg which near]]]] := aer_excess_path_tangent env st.
have ip := aer_excess_path_positive env st.
have gp : 0 < g t by rewrite same.
have dm := @aer_witness_penalty_derivative Z g t d (dZ t) b gp dg (aer_excess_second env st).
exists ((dZ t+2* b* g t-(Z t/g t+b)* d)/g t); split.
- by rewrite ler_pdivrMr // mul0r subr_le0 same; exact (bounds t d it which).
exists (fun x => Z x/g x+b*(2* x-L (g x))),r; split=> //.
- by rewrite /f same (aer_excess_path_level env st).
move=> x /andP[tx xv] xr.
have ix := introT andP (conj (le_trans ut (ltW tx)) xv).
have sx := sub _ ix.
have [gx le] := andP (near _ sx (ltac:(by rewrite gtr0_norm ?subr_gt0))).
have px := lt_le_trans gx le.
rewrite /f (aer_excess_path_level env sx).
apply: lerD.
- by apply: ler_wpM2l; [exact (andP (aer_excess_order env sx).1).1|rewrite (lef_pV2 px gx)].
by apply: (ler_wpM2l bn); rewrite lerD2l lerN2 real_logarithm_order.
Qed.
End WitnessPenalty.
