(** OpenAI (2026), Lemmas 2.9 and 2.10. Differentiation
    of a Gaussian integral in the scale variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives RealExponentialSealed RealPower
  CircularTrigonometrySealed MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic RealMetricBackground MeasurableFunctionUP PartialFunctionUP
  PartialFunctionBasic.
From OpenAI2026aer Require Import GaussianKernel LaplaceDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianDifferentiation.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation U s := (2^-1 * ((s : R)^+2)^-1).

(** Source for [aer_inverse_power_derivative]: blueprint
    eq:lt:gaussian-curved. The power occurs in the normalisation. *)
Lemma aer_inverse_power_derivative (k : nat) (s : R) :
  0 < s -> D (fun r => (r^+k)^-1) s (-k%:R * (s^+k)^-1/s).
Proof.
move=> sp.
have sn := lt0r_neq0 sp.
have pn := lt0r_neq0 (exprn_gt0 k sp).
have dk := real_curve_derivative_compose (real_curve_power_actual_derivative s k)
  (real_curve_reciprocal_actual_derivative pn).
have eqn : k%:R*s^+k.-1 = k%:R*s^+k/s.
  case: k dk pn=> [|i] _ _; first by rewrite !mul0r.
  by rewrite /= exprS [s * _]mulrC mulrA mulfK.
rewrite eqn in dk.
have scale : k%:R*s^+k/s * -((s^+k)^-1)^+2 = -k%:R * (s^+k)^-1 /s.
  by field; rewrite ?(negbTE sn) ?(negbTE pn).
by rewrite scale in dk.
Qed.

(** Source for [aer_gaussian_parameter_derivative]: blueprint
    eq:lt:gaussian-curved. The parameter is 1/(2s squared). *)
Lemma aer_gaussian_parameter_derivative (s : R) :
  0 < s -> D (fun r => U r) s (-((s^+2)^-1/s)).
Proof.
move=> sp.
have der := real_curve_derivative_scale 2^-1 (aer_inverse_power_derivative 2 sp).
have eqn : 2^-1 * (-2 * (s^+2)^-1/s) = -((s^+2)^-1/s).
  by field; rewrite (gt_eqF sp).
by rewrite eqn in der.
Qed.
Variables (Y : metricType R) (x : Y) (m : nat).
Local Notation G s := (@aer_gaussian R Y x s m).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).
Local Notation P s := (Z*((s : R)^+m)^-1).

(** Source for [aer_gaussian_rate]: blueprint eq:lt:gaussian-curved.
    This is the derivative with respect to the logarithm of s. *)
Definition aer_gaussian_rate (s : R) (y : Y) :=
  ((mdist x y/s)^+2-m%:R)*G s y.

(** Source for [aer_gaussian_laplace]: blueprint lt:new-chart-tail.
    Separate the normalisation from the exponential. *)
Lemma aer_gaussian_laplace (s : R) (y : Y) :
  G s y = P s * E (-(U s * (mdist x y)^+2)).
Proof.
by rewrite /aer_gaussian exprMn exprVn; congr (_ * E (- _)); ring.
Qed.

(** Source for [aer_gaussian_product_derivative]: blueprint
    eq:lt:gaussian-curved. The moments I and J are taken with
    respect to the unnormalised exponential. *)
Lemma aer_gaussian_product_derivative (I J : R -> R) (s : R) :
  0 < s -> D I (U s) (-J (U s)) ->
  D (fun r => P r * I (U r)) s
    (P s * ((s^+2)^-1*J (U s) - m%:R*I (U s))/s).
Proof.
move=> sp dI.
have chain := real_curve_derivative_compose (aer_gaussian_parameter_derivative sp) dI.
have pref := real_curve_derivative_scale Z (aer_inverse_power_derivative m sp).
have prod := real_curve_derivative_product pref chain.
have eqn : Z*(-m%:R*(s^+m)^-1/s)*I (U s) +
    P s * (-((s^+2)^-1/s) * -J (U s)) =
    P s * ((s^+2)^-1*J (U s) - m%:R*I (U s))/s by ring.
by rewrite eqn in prod.
Qed.
Variables (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation line := (real_line_metric R).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_gaussian_differentiation]: blueprint
    eq:lt:gaussian-curved and eq:lt:height-gaussian. The projection
    p retains the base variable of the point of integration. *)
Theorem aer_gaussian_differentiation (p : X -> Y) (f : X -> R) :
  is_measure_measurable_function mu
    (partial_function_total (fun q => ((mdist x (p q))^+2 : line))) ->
  summable_real_functions mu f ->
  exists I J : R -> R, forall s, 0 < s ->
    integral (fun q => G s (p q) * f q) (I s) /\
    integral (fun q => aer_gaussian_rate s (p q) * f q) (J s) /\
    D I s (J s/s).
Proof.
move=> mt sf.
pose t q := (mdist x (p q))^+2.
have t0 q : 0 <= t q := sqr_ge0 _.
have [I [J moments]] := aer_laplace_integrals_exist mm t0 mt sf.
exists (fun r => P r * I (U r)),
  (fun r => P r * ((r^+2)^-1*J (U r) - m%:R*I (U r))).
move=> s sp.
have up : 0 < U s by rewrite mulr_gt0 ?invr_gt0 ?exprn_gt0.
have [first second] := moments _ up.
split.
- have eqn : (fun q => G s (p q) * f q) =
      (fun q => P s * (E (-(U s * t q))*f q)).
    by apply: funext=> q; rewrite aer_gaussian_laplace mulrA.
  by rewrite eqn; exact: (real_total_integral_scale mm _ first).
split.
- have a := real_total_integral_scale mm (s^+2)^-1 second.
  have b := real_total_integral_scale mm m%:R first.
  have rate := real_total_integral_scale mm (P s) (real_total_integral_subtract mm a b).
  have eqn : (fun q => aer_gaussian_rate s (p q)*f q) =
      (fun q => P s * ((s^+2)^-1 * (t q * E (-(U s * t q))*f q) -
        m%:R * (E (-(U s * t q))*f q))).
    apply: funext=> q; rewrite /aer_gaussian_rate aer_gaussian_laplace /t exprMn exprVn.
    by ring.
  by rewrite eqn.
exact: (aer_gaussian_product_derivative sp (aer_laplace_derivative mm t0 sf moments up)).
Qed.
(** Source for [aer_gaussian_square_derivative]: blueprint
    eq:lt:gaussian-curved. The term 2I contributes twice the
    signed mass to the measure L. *)
Lemma aer_gaussian_square_derivative (I : R -> R) (s J : R) :
  0 < s -> D I s (J/s) ->
  D (fun r => r^+2*I r) s (s^+2*(2*I s + J)/s).
Proof.
move=> sp dI.
have prod := real_curve_derivative_product (real_curve_power_actual_derivative s 2) dI.
have eqn : 2*s^+2%N.-1*I s + s^+2*(J/s) = s^+2*(2*I s + J)/s.
  by rewrite /= expr1; field; rewrite (gt_eqF sp).
by rewrite eqn in prod.
Qed.
End GaussianDifferentiation.
