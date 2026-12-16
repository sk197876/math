(** OpenAI (2026), Lemma 5.2 and Proposition 5.4.
    Control of the speed by differentiable supports. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSlope.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_slope]: blueprint eq:ex:derivatives
    and pk:witnesses. Subtract an affine function with the
    prescribed slope, then apply interval comparison. *)
Theorem aer_excess_slope (a b C : R) (f : line -> line) :
    a <= b ->
    (forall x, a <= x <= b -> {for x, continuous f}) ->
    (forall t, a <= t < b -> exists d, d <= C /\ aer_excess_support f t b d) ->
    f b-f a <= C*(b-a).
Proof.
move=> ab cf bound.
pose F := fun t : line => (f t-C*t : line).
have cF x (ix : a <= x <= b) : {for x, continuous F}.
  apply: cvgB; first exact (cf _ ix).
  by apply: cvgM; [exact: cvg_cst|exact: cvg_id].
suffices le : F b <= F a by rewrite /F in le; rewrite mulrBr; lra.
apply: (aer_excess_upper_support ab cF)=> t it.
have [d [dc [g [r [dg rp same upper]]]]] := bound _ it.
exists (d-C); split; first by rewrite subr_le0.
exists (fun x => g x-C*x),r; split=> //.
- exact (has_real_curve_derivative_subtract dg (scalar_slope_actual_derivative C t)).
- by rewrite /F same.
by move=> u iu near; rewrite /F lerD2r (upper _ iu near).
Qed.

(** Source for [aer_excess_level_slope]: blueprint
    eq:ex:derivatives. The logarithm of each lower
    support yields an upper support for the level. *)
Lemma aer_excess_level_slope (a b K t C d : R) (I A : R -> R) :
    a <= t < b -> 0 <= K -> 0 <= C -> 0 < I t -> -C*I t <= d ->
    aer_excess_tangent a b K t I A d ->
    exists v, v <= 2+C /\ aer_excess_support (fun u => 2*u-L (I u)) t b v.
Proof.
move=> /andP[at0 tb] kn cn ip low [g [x [r [rp same dg which near]]]].
have bound : -C*I t <= x.
  case: which=> [[_ ->]|[_ ->]] //.
  by apply: (ler_wpM2r (ltW ip)); lra.
have gt : 0 < g t by rewrite same.
exists (2-x/g t); split.
- have le : -C <= x/g t by rewrite same ler_pdivlMr.
  by lra.
exists (fun u => 2*u-L (g u)),r; split=> //.
- exact (aer_excess_level_derivative gt dg).
- by rewrite same.
move=> u /andP[tu ub] ur.
have iu := introT andP (conj (le_trans at0 (ltW tu)) ub).
have [gu le] := andP (near _ iu (ltac:(by rewrite gtr0_norm ?subr_gt0))).
by rewrite lerD2l lerN2 (real_logarithm_order gu (lt_le_trans gu le)).
Qed.

(** Source for [aer_excess_level_increment]: blueprint
    eq:ex:derivatives. This estimate uses only the
    derivative of the mass and the local formula for
    the envelope away from the coincidence set. *)
Theorem aer_excess_level_increment (a b K C : R) (I : line -> line)
    (A d : R -> R) :
    a <= b -> 0 <= K -> 0 <= C ->
    (forall t, a <= t <= b -> 0 < I t) ->
    (forall t, a <= t <= b -> {for t, continuous I}) ->
    (forall t, a <= t < b -> -C*I t <= d t) ->
    (forall t, a <= t < b -> aer_excess_tangent a b K t I A (d t)) ->
    (2*b-L (I b))-(2*a-L (I a)) <= (2+C)*(b-a).
Proof.
move=> ab kn cn pos cont bound tangent.
apply: (@aer_excess_slope a b (2+C) (fun u => (2*u-L (I u) : line)) ab).
- move=> t it; apply: cvgB; first by apply: cvgM; [exact: cvg_cst|exact: cvg_id].
  have lp : {for I t, continuous (L : line -> line)}.
    have di := scalar_slope_actual_derivative 1 (I t).
    have id : (fun x : R => 1*x) = id by apply: funext=> x; rewrite mul1r.
    rewrite id in di.
    exact (real_derivative_continuous_at (aer_logarithmic_derivative di (pos _ it))).
  exact (@continuous_comp line line line I L t (cont _ it) lp).
move=> t it.
have h := introT andP (conj (andP it).1 (ltW (andP it).2)).
exact (@aer_excess_level_slope a b K t C (d t) I A it kn cn (pos _ h)
  (bound _ it) (tangent _ it)).
Qed.
End ExcessSlope.
