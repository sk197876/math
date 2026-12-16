(** OpenAI (2026), Lemma 7.2. From the three first variation tests to the rates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation ContactPotential ContactRegularDerivative FailureRates
  FailureMoments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailurePath.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m u e t : R) (A H : R -> R).
Local Notation V := (fun x => H x+t).
Local Notation P := (fun x => A x/V x).

(** Source for [aer_failure_path]: blueprint eq:ce:limitidentities.
    The two functions are differentiable for each positive
    radius. The values of the other moments need only be
    specified at the radius in question. *)
Definition aer_failure_path r :=
  exists d z N W, [ /\ D A r d, D H r z &
    @aer_failure_moments R m e (A r) (H r) N W (r* d) (r* z) ].

(** Source for [aer_failure_path_rates]: blueprint eq:ce:limitfrequency.
    The additive perturbation is independent of the radius,
    so the derivative of the height is unchanged. *)
Theorem aer_failure_path_rates r :
    0 <= u <= 1/100 -> 0 < t -> e <= u* t ->
    aer_failure_path r ->
    @aer_failure_rates R m u P V r.
Proof.
move=> us tp et [d [z [N [W [da dh data]]]]].
have hn := aer_failure_height_nonnegative data.
have hp : 0 < V r by lra.
have vh := aer_contact_derivative_add dh (@aer_contact_constant_derivative R t r).
rewrite addr0 in vh.
have nz := lt0r_neq0 hp.
have dv := real_curve_derivative_compose vh (real_curve_reciprocal_actual_derivative nz).
have dp := real_curve_derivative_product da dv.
have dl := aer_logarithmic_derivative vh hp.
have bounds := aer_failure_regularised data us tp et.
exists (d*(V r)^-1+A r*(z*(-((V r)^-1)^+2))),(z/V r),(N/V r),
  (Num.sqrt (W/V r)),(r* d/V r),(r* z/V r).
split=> //; last by rewrite mulrA.
by field.
Qed.
End FailurePath.
