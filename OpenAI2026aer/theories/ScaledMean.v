(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    We use the inverse radius s and the parameter c equal to its square. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground CompactNearbyUniformContinuity NormDifferentialUP
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import MeanCutoff InwardCalculus RealIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScaledMean.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Variables (m : nat) (F : R -> R) (r : R).
Hypotheses (m0 : (0 < m)%N) (r0 : 0 < r)
  (rate : forall c, 0 < c -> 1 <= c*r^+2 ->
    exists v, D F c v /\ m%:R*F c+2*c*v <= 0).
Local Notation G := (fun s : R => s^+m*F (s^+2)).

(** Source for [aer_scaled_mean_nonincreasing]: blueprint lt:monotonicity,
    eq:lt:mon:upper. The comparison includes the outer radius. *)
Theorem aer_scaled_mean_nonincreasing (s t : R) :
  r^-1 <= s <= t -> G t <= G s.
Proof.
move=> /andP[rs st].
rewrite -subr_le0 -[0](mul0r (t-s)).
apply: (@aer_upper_slope R G s t 0 st)=> x /andP[sx _].
have rx := le_trans rs sx.
have x0 : 0 < x by apply: lt_le_trans _ rx; rewrite invr_gt0.
have one : 1 <= x*r by rewrite -ler_pdivrMr // div1r.
have high : 1 <= x^+2*r^+2 by rewrite -exprMn; exact: exprn_ege1.
have [v [df sign]] := @rate _ (exprn_gt0 2 x0) high.
have d2 := real_curve_derivative_compose (real_curve_power_actual_derivative x 2) df.
have dg := real_curve_derivative_product (real_curve_power_actual_derivative x m) d2.
eexists; split; first exact dg.
have eqn : m%:R*x^+m.-1*F (x^+2)+x^+m*(2*x*v) =
    x^+m.-1*(m%:R*F (x^+2)+2*x^+2*v).
  have exp : x^+m = x*x^+m.-1 by rewrite -exprS (prednK m0).
  by rewrite exp; ring.
rewrite expr1 eqn; exact: (mulr_ge0_le0 (ltW (exprn_gt0 _ x0)) sign).
Qed.
End ScaledMean.
