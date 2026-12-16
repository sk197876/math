(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The derivative of the radial weight with respect to the
    squared distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.
From OpenAI2026aer Require Import RadialKernel RadialWeights.
From OpenAI2026aer Require Import PositivePower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarWeight.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_phi_derivative]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Theorem aer_phi_derivative (p : nat) (r t : R) :
  (2 <= p)%N ->
  D (aer_phi p r) t (-((r^+2)^-1) * (p%:R*aer_phi p.-1 r t)).
Proof.
case: p=> [|[|p]] // _.
pose c := -((r^+2)^-1).
pose a : R -> R := fun x => c*x+1.
have da : D a t c.
  exact: real_curve_derivative_from_differential ((allard_slice_smooth_affine c 1).2 t).
have dg := aer_positive_power_derivative p (a t).
have diff := real_curve_derivative_compose da dg.
have eqn x : a x = 1-x/r^+2 by rewrite /a /c mulNr mulrC addrC.
have iden : a = fun x => 1-x/r^+2 by apply: funext.
by rewrite iden in diff.
Qed.

(** Source for [aer_phi_scalar_field]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Theorem aer_phi_scalar_field (p : nat) (r : R) :
  (3 <= p)%N -> is_norm_class_one_field abs abs setT (aer_phi p r)
    (fun t => coef (-((r^+2)^-1) * (p%:R*aer_phi p.-1 r t))).
Proof.
move=> p3.
have p2 : (2 <= p.-1)%N by case: p p3.
apply: aer_scalar_test_field.
- by move=> t; exact: aer_phi_derivative (leq_trans (erefl true : (2 <= 3)%N) p3).
move=> t; eexists.
exact: (real_curve_derivative_scale _ (real_curve_derivative_scale _
  (aer_phi_derivative r t p2))).
Qed.
End ScalarWeight.
