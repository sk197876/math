(** OpenAI (2026), Lemma 7.2. The derivative with respect to the radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.
From OpenAI2026aer Require Import RadialWeights GaussianDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureOutwardDerivative.
Variables (R : realType) (m : nat).
Local Notation D := (@has_real_curve_derivative R).
Variables I J : R -> R.
Hypothesis der : forall u, 0 < u -> D I u (-J u).
Local Notation beta r := (((r:R)^+2)^-1).
Variable r : R.
Hypothesis rp : 0 < r.

(** Source for [aer_failure_outward_scale]: blueprint eq:ce:limitfrequency.
    The factor r to the power minus m is the same in
    the two terms defining the frequency. *)
Lemma aer_failure_outward_scale (g : R -> R) b :
    D g r b -> exists x, D (fun s => g s/s^+m) r x /\
    r* x = (r* b-m%:R* g r)/r^+m.
Proof.
move=> dg.
have d := real_curve_derivative_product dg (aer_inverse_power_derivative m rp).
eexists; split; first exact d.
by field; rewrite ?(gt_eqF rp) ?(gt_eqF (exprn_gt0 m rp)).
Qed.

(** Source for [aer_failure_outward_height]: blueprint eq:ce:limitidentities.
    Differentiate in the physical radius to obtain r times
    the derivative of the normalised height. *)
Theorem aer_failure_outward_height :
    exists x, D (fun s => I (beta s)/s^+m) r x /\
      r* x = (2* beta r* J (beta r)-m%:R* I (beta r))/r^+m.
Proof.
have pos : 0 < beta r by rewrite invr_gt0 exprn_gt0.
have dh := real_curve_derivative_compose (aer_inverse_power_derivative 2 rp) (@der (beta r) pos).
have [x [dx eqn]] := aer_failure_outward_scale dh.
exists x; split=> //; rewrite eqn.
by field; rewrite ?(gt_eqF rp) ?(gt_eqF (exprn_gt0 m rp)) ?(gt_eqF (exprn_gt0 2 rp)).
Qed.

(** Source for [aer_failure_outward_mass]: blueprint eq:ce:limitidentities.
    Two powers of the radius in the signed mass cancel the
    inverse square arising from the derivative of the kernel. *)
Theorem aer_failure_outward_mass :
    exists x, D (fun s => s^+2* I (beta s)/s^+m) r x /\
      r* x = ((2-m%:R)*(r^+2* I (beta r))+2* J (beta r))/r^+m.
Proof.
have pos : 0 < beta r by rewrite invr_gt0 exprn_gt0.
have dh := real_curve_derivative_compose (aer_inverse_power_derivative 2 rp) (@der (beta r) pos).
have da := real_curve_derivative_product (real_curve_power_actual_derivative r 2) dh.
have [x [dx eqn]] := aer_failure_outward_scale da.
exists x; split=> //; rewrite eqn /= expr1.
by field; rewrite ?(gt_eqF rp) ?(gt_eqF (exprn_gt0 m rp)) ?(gt_eqF (exprn_gt0 2 rp)).
Qed.
End FailureOutwardDerivative.
