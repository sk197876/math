(** OpenAI (2026), Proposition 8.4, blueprint in:finish,
    eq:in:heightlower. The square of the height in a smaller ball
    controls the weighted height at the original radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation RadialWeights.
From Federer Require Import FlatExponentialPowerBound MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci MeasureRestriction
  MeasureIntegralComparison RestrictedIntegralIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightLower.
Variables (R : realType) (X : choiceType).
Local Notation L := (@RealExponential.logarithm R).
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Local Notation integral nu f a := (is_measure_integral nu (real_total_integrand f) a%:E).

(** Source for [aer_restricted_majorant]: blueprint in:finish,
    eq:in:heightlower. The integrand on the whole space vanishes
    outside the region of comparison. *)
Lemma aer_restricted_majorant (D : set X) (f g : X -> R) (a b : R) :
  measure_measurable mu D -> integral mu f a ->
  integral (measure_restrict mu D) g b ->
  (forall x, D x -> f x <= g x) -> (forall x, ~ D x -> f x = 0) ->
  a <= b.
Proof.
move=> meas first second inside outside.
have ext := (@restricted_integral_zero_extension_iff R X mu is_mu D _ _ meas).1 second.
rewrite -lee_fin; apply: (@measure_integral_monotone R X mu is_mu _ _ _ _ first ext).
apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _
  (measure_almost_everywhere_true is_mu))=> x _.
case: (pselect (D x))=> dx.
- exists (f x)%:E, (g x)%:E; split; first by apply/real_total_integrand_graph.
  split; last by rewrite lee_fin inside.
  apply/partial_function_zero_extension_graph; left; split=> //.
  by apply/real_total_integrand_graph.
exists (f x)%:E, 0%E; split; first by apply/real_total_integrand_graph.
split; last by rewrite (outside x dx) lexx.
by apply/partial_function_zero_extension_graph; right.
Qed.

(** Source for [aer_restricted_minorant]: blueprint in:finish,
    eq:in:selectedenergy. The whole-space majorant may be positive
    outside the ball. *)
Lemma aer_restricted_minorant (D : set X) (f g : X -> R) (a b : R) :
  measure_measurable mu D -> integral (measure_restrict mu D) f a ->
  integral mu g b -> (forall x, D x -> f x <= g x) ->
  (forall x, ~ D x -> 0 <= g x) -> a <= b.
Proof.
move=> meas first second inside outside.
have ext := (@restricted_integral_zero_extension_iff R X mu is_mu D _ _ meas).1 first.
rewrite -lee_fin; apply: (@measure_integral_monotone R X mu is_mu _ _ _ _ ext second).
apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _
  (measure_almost_everywhere_true is_mu))=> x _.
case: (pselect (D x))=> dx.
- exists (f x)%:E, (g x)%:E; split.
  + apply/partial_function_zero_extension_graph; left; split=> //.
    by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin inside.
exists 0%E, (g x)%:E; split; first by apply/partial_function_zero_extension_graph; right.
split; first by apply/real_total_integrand_graph.
by rewrite lee_fin outside.
Qed.

Variables (m p : nat) (t z h : X -> R) (I J : R -> R).
Local Notation H := (aer_normalised_moment (m%:R:R) I).
Local Notation tube r := [set x | t x < r^+2].
Hypotheses (p2 : (2 <= p)%N) (h1 : forall x, h x <= 1)
  (moments : aer_radial_integrals mu p.-1 t
    (fun x => 2 * p%:R * (z x)^+2 * h x) I J).

(** Source for [aer_inner_height_upper]: blueprint in:finish,
    eq:in:heightlower. Use only the upper bound one for the factor
    coming from the radial projection. *)
Lemma aer_inner_height_upper (r a : R) :
  0 < r -> measure_measurable mu (tube r) ->
  integral (measure_restrict mu (tube r)) (fun x => (z x)^+2) a ->
  H (-L r)*r^+m <= 2 * p%:R * a.
Proof.
move=> r0 meas second.
have rr : 0 < (r^+2)^-1 by rewrite invr_gt0 exprn_gt0.
have first := aer_radial_moment moments rr.
have high := @real_total_integral_scale R X _ (measure_restrict_is_measure is_mu (tube r))
  _ _ (2 * p%:R) second.
rewrite (aer_normalised_moment_radius m _ r0) mulrAC mulVf ?mul1r ?gt_eqF ?exprn_gt0 //.
apply: (aer_restricted_majorant meas first high).
- move=> x _; have t0 := aer_radial_argument moments x.
  have /andP[lo hi] := aer_phi_bounds p.-1 r t0.
  have coeff : 0 <= (2 * p%:R:R) * (z x)^+2 by apply: mulr_ge0; [rewrite mulr_ge0 ?ler0n | exact: sqr_ge0].
  have small := ler_wpM2l lo (h1 x); rewrite mulr1 in small.
  rewrite mulrCA -[leRHS]mulr1.
  exact: (ler_wpM2l coeff (le_trans small hi)).
move=> x dx.
have outside : r^+2 <= t x by rewrite leNgt; exact/negP.
have exp : (0 < p.-1)%N by exact: (ltnW (aer_radial_exponent moments)).
by rewrite -/(aer_phi p.-1 r (t x)) (aer_phi_outside exp r0 outside) mul0r.
Qed.

(** Source for [aer_inner_height_lower]: blueprint in:finish,
    eq:in:heightlower. At ratio l the lower comparison constant is
    multiplied by l to the power m and divided by 2p. *)
Theorem aer_inner_height_lower (l r c a : R) :
  0 < l -> 0 < r -> 0 < c ->
  measure_measurable mu (tube (l*r)) ->
  integral (measure_restrict mu (tube (l*r))) (fun x => (z x)^+2) a ->
  c*H (-L r) <= H (-L (l*r)) ->
  0 < c * l^+m/(2 * p%:R) /\
    c * l^+m/(2 * p%:R) * H (-L r)*r^+m <= a.
Proof.
move=> l0 r0 c0 meas square lower.
have large : 0 < (2 * p%:R:R) by rewrite mulr_gt0 // ltr0n; exact: (leq_trans (leqnSn 1) p2).
have lr := mulr_gt0 l0 r0.
split; first by rewrite divr_gt0 // mulr_gt0 // exprn_gt0.
have high := aer_inner_height_upper lr meas square.
have bound := le_trans (ler_wpM2r (ltW (exprn_gt0 m lr)) lower) high.
have eqn : c * l^+m/(2 * p%:R) * H (-L r)*r^+m =
    (c*H (-L r)*(l*r)^+m)/(2 * p%:R) by rewrite exprMn; ring.
by rewrite eqn ler_pdivrMr // (mulrC a).
Qed.
End HeightLower.
