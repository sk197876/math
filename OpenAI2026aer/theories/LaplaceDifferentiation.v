(** OpenAI (2026), Lemmas 2.9 and 2.10. Differentiation with
    respect to the coefficient of the squared distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialDifferentiation.
From mathcomp Require Import normedtype.
From Federer Require Import RealMetricBackground MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  TotalScalarMeasurability RealTotalMeasurabilityProjection.

From OpenAI2026aer Require Import RadialIntegrability RealIntegrals ExponentialRemainder.
From Federer Require Import RealDerivativeContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LaplaceDifferentiation.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_derivative_of_absolute_remainder]: blueprint
    eq:lt:gaussian-curved. The density may change sign. *)
Lemma aer_derivative_of_absolute_remainder (f : R -> R) (u v C r : R) :
  0 < r ->
  (forall z, `|z| < r -> `|f (u+z)-f u-z*v| <= C*z^+2) ->
  D f u v.
Proof.
move=> r0 bound eps eps0.
have pos : 0 < `|C|+1 by have := normr_ge0 C; lra.
exists (Num.min r (eps/(`|C|+1))); split; first by rewrite lt_min r0 divr_gt0.
move=> z /andP[z0]; rewrite lt_min=> /andP[small ratio].
have hi := bound z small.
have nz : z != 0 by move: z0; rewrite normr_gt0.
have eqn : (f (u+z)-f u)/z-v = (f (u+z)-f u-z*v)/z by field.
rewrite eqn normrM normfV ltr_pdivrMr //.
apply: le_lt_trans hi _.
have step : C* `|z| < eps.
  move: ratio; rewrite ltr_pdivlMr // mulrC.
  by move=> rat; apply: le_lt_trans _ rat; apply: (ler_wpM2r (ltW z0)); have := ler_norm C; lra.
have sq : z^+2 = `|z|* `|z| by rewrite -expr2 -normrX ger0_norm ?sqr_ge0.
by rewrite sq mulrA ltr_pM2r.
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Local Notation line := (real_line_metric R).
Local Notation measurable f :=
  (is_measure_measurable_function mu (partial_function_total (f : X -> line))).

(** Source for [aer_laplace_integrals]: blueprint eq:lt:gaussian-curved
    and eq:lt:height-gaussian. In the application t is the squared
    distance from the centre of the Gaussian. *)
Definition aer_laplace_integrals (t f : X -> R) (I J : R -> R) :=
  forall u, 0 < u ->
    integral (fun x => E (-(u * t x))*f x) (I u) /\
    integral (fun x => t x*E (-(u * t x))*f x) (J u).

(** Source for [aer_laplace_derivative]: blueprint eq:lt:gaussian-curved.
    Integrate the uniform remainder against the absolute value of
    the density. *)
Theorem aer_laplace_derivative (t f : X -> R) (I J : R -> R) (u : R) :
  (forall x, 0 <= t x) -> summable_real_functions mu f ->
  aer_laplace_integrals t f I J -> 0 < u -> D I u (-J u).
Proof.
move=> t0 sf moments u0.
have [M mass] := summable_real_absolute is_mu sf.
pose K := (4/u)^+2.
apply: (@aer_derivative_of_absolute_remainder I u (-J u) (K*M) (u/2)
  (ltac:(by rewrite divr_gt0))).
move=> z small.
have next : 0 < u+z by move: small; rewrite ltr_norml=> /andP[lo _]; lra.
have difference := real_total_integral_subtract is_mu
  (moments _ next).1 (moments _ u0).1.
have slope := @real_total_integral_scale R X mu is_mu _ _ z (moments _ u0).2.
have error := real_total_integral_add is_mu difference slope.
rewrite mulrN opprK (mulrAC K M).
apply: (aer_real_integral_bound is_mu error mass)=> x.
have /andP[lo hi] := aer_laplace_remainder u0 small (t0 x).
rewrite (mulrA z) -mulrBl -mulrDl normrM (ger0_norm lo).
exact: (ler_wpM2r (normr_ge0 (f x)) hi).
Qed.
(** Source for [aer_summable_bounded_factor]: blueprint
    eq:lt:gaussian-curved. The fixed density includes the cut-off.
    It suffices to bound the continuous factor on the half-line. *)
Lemma aer_summable_bounded_factor (t f : X -> R) (F : R -> R) (B : R) :
  (forall x, 0 <= t x) -> measurable t ->
  summable_real_functions mu f ->
  continuous (F : line -> line) -> (forall y, 0 <= y -> `|F y| <= B) ->
  summable_real_functions mu (fun x => F (t x)*f x).
Proof.
move=> t0 mt sf cont bound.
have [M mass] := summable_real_absolute is_mu sf.
have [N total] := sf.
have meas : measurable (fun x => F (t x)).
  apply: (@total_scalar_real_measurable R X mu is_mu).
  exact: (@total_scalar_continuous_operation R X mu is_mu t F cont
    (real_total_scalar_measurable is_mu mt)).
have mf := @real_total_measurability_projection R X mu is_mu f total.1.
have high := @real_total_integral_scale R X mu is_mu _ _ B mass.
have sum : summable_real_functions mu (fun x => B* `|f x|) by exists (B*M).
apply: (aer_summable_by_comparison is_mu (aer_real_product_measurable is_mu meas mf) sum).
by move=> x; rewrite normrM; exact: (ler_wpM2r (normr_ge0 (f x)) (bound _ (t0 x))).
Qed.

(** Source for [aer_laplace_continuous]: blueprint eq:lt:gaussian-curved.
    We use continuity in the distance variable. *)
Lemma aer_laplace_continuous (u : R) :
  continuous (fun y : line => (E (-(u*y)) : line)).
Proof.
have eqn : (fun y : line => (E (-(u*y)) : line)) =
           (fun y : line => (E (-u*y) : line)) by apply: funext=> y; rewrite mulNr.
rewrite eqn; move=> y.
exact: (real_derivative_continuous_at (aer_inward_exponential_derivative (-u) y)).
Qed.
(** Source for [aer_laplace_integrals_exist]: blueprint
    eq:lt:gaussian-curved and eq:lt:height-gaussian. The two
    factors are bounded by one and by 1/u respectively. *)
Theorem aer_laplace_integrals_exist (t f : X -> R) :
  (forall x, 0 <= t x) -> measurable t -> summable_real_functions mu f ->
  exists I J, aer_laplace_integrals t f I J.
Proof.
move=> t0 mt sf.
have pick u : exists a, 0 < u ->
    integral (fun x => E (-(u * t x))*f x) a.
  case: (ltP 0 u)=> u0; last by exists 0.
  have high y : 0 <= y -> `|E (-(u*y))| <= 1.
    move=> y0.
    by rewrite gtr0_norm ?(real_exponential_positive laws) //
      -(real_exponential_zero laws) real_exponential_order oppr_le0 mulr_ge0 // ltW.
  have [a ha] := aer_summable_bounded_factor t0 mt sf (@aer_laplace_continuous u) high.
  by exists a.
have pick' u : exists b, 0 < u ->
    integral (fun x => t x*E (-(u * t x))*f x) b.
  case: (ltP 0 u)=> u0; last by exists 0.
  have cont : continuous (fun y : line => (y*E (-(u*y)) : line)).
    change (continuous (fun y : R^o => y*E (-(u*y)))).
    move=> y; apply: cvgM; first exact: cvg_id.
    exact: (@aer_laplace_continuous u y).
  have high y : 0 <= y -> `|y*E (-(u*y))| <= 1/u.
    move=> y0; rewrite (ger0_norm (mulr_ge0 y0 (ltW (real_exponential_positive laws _)))).
    have hi := aer_exponential_moment (n:=1%N) isT u0 y0.
    by rewrite !expr1 in hi.
  have [b hb] := aer_summable_bounded_factor t0 mt sf cont high.
  by exists b.
have [I first] := choice pick.
have [J second] := choice pick'.
by exists I, J; move=> u u0; split; [apply: first | apply: second].
Qed.
End LaplaceDifferentiation.
