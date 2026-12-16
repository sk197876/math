(** OpenAI (2026), Lemma 5.2 and Proposition 5.4.
    Lower supports for the envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSupport.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_tangent]: blueprint eq:ex:derivatives.
    On a reset take the mass as the differentiable lower
    support. Elsewhere the envelope itself agrees locally
    with an exponential. *)
Definition aer_excess_tangent (a b K t : R) (I A : R -> R) (dA : R) :=
  exists (g : R -> R) (d r : R),
    [ /\ 0 < r, g t = I t, diff g t d,
      (I t = A t /\ d = dA) \/ (I t != A t /\ d = K*I t) &
      forall u, a <= u <= b -> `|u-t| < r -> 0 < g u <= I u ].

Local Lemma positive (g : R -> R) t d :
    diff g t d -> 0 < g t ->
    exists r : R, 0 < r /\ forall u, `|u-t| < r -> 0 < g u.
Proof.
move=> dg gp.
have nb : nbhs (g t : line) (ball (g t) (g t)) by apply/nbhs_ballP; exists (g t).
have /nbhs_ballP[r rp close] := real_derivative_continuous_at dg nb.
exists r; split=> // u small.
have lo : `|g t-g u| < g t by apply: close; change (is_true (`|t-u| < r)); rewrite distrC.
by rewrite ltr_norml in lo; move/andP: lo=> [_ hi]; lra.
Qed.

(** Source for [aer_excess_tangent_exists]: blueprint
    eq:ex:derivatives. A lower support with the prescribed
    slope exists at every point, including both endpoints. *)
Theorem aer_excess_tangent_exists (a b K t : R) (I A : R -> R) dA :
    0 < I t -> diff A t dA ->
    (forall u, a <= u <= b -> A u <= I u) ->
    (I t != A t -> exists r : R, 0 < r /\ forall u, a <= u <= b ->
      `|u-t| < r -> I u = E (K*(u-t))*I t) ->
    aer_excess_tangent a b K t I A dA.
Proof.
move=> ip da lower free.
case: (eqVneq (I t) (A t))=> same.
- have ap : 0 < A t by rewrite -same.
  have [r [rp pos]] := positive da ap.
  exists A,dA,r; split=> //; first by left.
  move=> u iu near; by rewrite (pos _ near) (lower _ iu).
have [r [rp local0]] := free same.
pose c := E (-K*t)*I t.
pose g := fun u => c*E (K*u).
have eqn u : g u = E (K*(u-t))*I t.
  rewrite /g /c mulrAC -(real_exponential_add laws).
  by have -> : -K*t+K*u = K*(u-t) by ring.
have at0 : g t = I t by rewrite eqn subrr mulr0 (real_exponential_zero laws) mul1r.
have der := real_curve_derivative_scale c (aer_inward_exponential_derivative K t).
have dv : c*(K*E (K*t)) = K*I t by rewrite mulrCA -at0.
rewrite dv in der.
exists g,(K*I t),r; split=> //; first by right.
move=> u iu near; rewrite eqn (local0 _ iu near) lexx andbT.
exact (mulr_gt0 (real_exponential_positive laws _) ip).
Qed.

(** Source for [aer_excess_level_derivative]: blueprint
    eq:ex:barrier-derivative. The level formed from the
    lower support has the indicated derivative. *)
Lemma aer_excess_level_derivative (g : R -> R) t d :
    0 < g t -> diff g t d ->
    diff (fun u => 2*u-L (g u)) t (2-d/g t).
Proof.
move=> gt dg; exact (has_real_curve_derivative_subtract
  (scalar_slope_actual_derivative 2 t) (aer_logarithmic_derivative dg gt)).
Qed.

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation data := (@aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0
  a I A Z dA dZ D Y H).
Hypothesis env : data.

(** Source for [aer_excess_path_positive]: blueprint eq:ex:future. *)
Lemma aer_excess_path_positive t : path t -> 0 < I t.
Proof. by move=> it; rewrite (aer_excess_identity env it); exact (real_exponential_positive laws _). Qed.

(** Source for [aer_excess_path_level]: blueprint eq:ex:future. *)
Lemma aer_excess_path_level t : path t -> a t = 2*t-L (I t).
Proof.
move=> it; rewrite (aer_excess_identity env it) (real_logarithm_exponential laws).
by ring.
Qed.

(** Source for [aer_excess_path_tangent]: blueprint eq:ex:derivatives
    and pk:witnesses. The lower support suffices in one-sided
    comparisons on a traversal. *)
Theorem aer_excess_path_tangent t :
    path t -> aer_excess_tangent t0 te K t I A (dA t).
Proof.
move=> it.
exact (@aer_excess_tangent_exists t0 te K t I A (dA t)
  (aer_excess_path_positive it) (aer_excess_first env it)
  (fun u iu => (aer_excess_order env iu).2) (aer_excess_free env it)).
Qed.
End ExcessSupport.
