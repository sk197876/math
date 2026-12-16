(** OpenAI (2026), Proposition 5.4. The comparison function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBarrier.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (multi : bool) (b : R).

(** Source for [aer_excess_offset]: blueprint
    eq:ex:comparison and eq:ex:k-evolution.
    This is the increment of the coefficient of Z above
    one, divided by the moment coefficient. *)
Definition aer_excess_offset (a : R) :=
  if multi then a/64 else -2-(a^+2)^-1.

(** Source for [aer_excess_offset_rate]: blueprint eq:ex:barrier-derivative. *)
Definition aer_excess_offset_rate (a : R) :=
  if multi then 1/64 else 2*(a^+2)^-1/a.

(** Source for [aer_excess_inverse_coefficient]: blueprint eq:ex:k-evolution.
    This is the reciprocal of the moment coefficient.
    The parameter b is constant between two mergers. *)
Definition aer_excess_inverse_coefficient (a : R) := b-a^-1.

Local Notation p := aer_excess_offset.
Local Notation q := aer_excess_offset_rate.
Local Notation B := aer_excess_inverse_coefficient.

(** Source for [aer_excess_barrier]: blueprint eq:ex:comparison.
    Divide the comparison by the moment coefficient.
    Its sign is unchanged and the increment of the
    coefficient of Z has a simple derivative. *)
Definition aer_excess_barrier (a I Z U : R) :=
  B a*(I-Z)-U-p a*Z.

(** Source for [aer_excess_offset_derivative]: blueprint eq:ex:barrier-derivative. *)
Lemma aer_excess_offset_derivative (a : R) : 0 < a -> diff p a (q a).
Proof.
move=> ap; rewrite /p /q.
case: multi.
- have same : (fun t : R => t/64) = (fun t => 64^-1*t).
    by apply: funext=> t; rewrite mulrC.
  by rewrite same mul1r; exact (scalar_slope_actual_derivative _ _).
have der := has_real_curve_derivative_subtract
  (@aer_contact_constant_derivative R (-2) a) (aer_inverse_power_derivative 2 ap).
by rewrite mulNr mulNr sub0r opprK in der.
Qed.

(** Source for [aer_excess_inverse_coefficient_derivative]: blueprint eq:ex:k-evolution. *)
Lemma aer_excess_inverse_coefficient_derivative (a : R) :
    0 < a -> diff B a ((a^+2)^-1).
Proof.
move=> ap.
have der := has_real_curve_derivative_subtract
  (@aer_contact_constant_derivative R b a) (real_curve_reciprocal_actual_derivative
    (lt0r_neq0 ap)).
by rewrite sub0r opprK exprVn in der.
Qed.

Variables (I Z U : R -> R) (t dI dZ dU h : R).
Local Notation level := (fun v => 2*v-L (I v)).
Local Notation a := (level t).
Local Notation F := (fun v => aer_excess_barrier (level v) (I v) (Z v) (U v)).
Local Notation y := ((a^+2)^-1).

(** Source for [aer_excess_barrier_derivative]: blueprint
    eq:ex:barrier-derivative. This applies to any differentiable
    lower support in place of the envelope. *)
Theorem aer_excess_barrier_derivative :
    0 < I t -> 0 < a -> diff I t dI -> diff Z t dZ -> diff U t dU ->
    h*I t = (y+q a)*Z t-y*I t ->
    diff F t ((B a+h)*dI-2*h*I t-dU-(B a+p a)*dZ).
Proof.
move=> ip ap di dz du eqn.
have da := aer_excess_level_derivative ip di.
have der := has_real_curve_derivative_subtract
  (has_real_curve_derivative_subtract
    (real_curve_derivative_product
      (real_curve_derivative_compose da (aer_excess_inverse_coefficient_derivative ap))
      (has_real_curve_derivative_subtract di dz)) du)
  (real_curve_derivative_product
    (real_curve_derivative_compose da (aer_excess_offset_derivative ap)) dz).
have id0 : (2-dI/I t)*y*(I t-Z t)+B a*(dI-dZ)-dU-
    ((2-dI/I t)*q a*Z t+p a*dZ) =
    (2-dI/I t)*(-((y+q a)*Z t-y*I t))+B a*(dI-dZ)-dU-p a*dZ by ring.
rewrite id0 -eqn in der.
have id1 : (2-dI/I t)*(-(h*I t))+B a*(dI-dZ)-dU-p a*dZ =
    (B a+h)*dI-2*h*I t-dU-(B a+p a)*dZ by field; rewrite gt_eqF.
by rewrite id1 in der.
Qed.
End ExcessBarrier.
