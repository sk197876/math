(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Removal of the weight on the ball of radius three quarters. *)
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

From OpenAI2026aer Require Import HeightLower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerWeight.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (p : nat) (r a : R) (t : X -> R).
Local Notation D := [set x | t x < (3*r/4)^+2].
Local Notation mass f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation inner f b :=
  (is_measure_integral (measure_restrict mu D) (real_total_integrand f) b%:E).
Local Notation w := ((7/16:R)^+p).
Hypotheses (r0 : 0 < r) (a0 : 0 <= a) (t0 : forall x, 0 <= t x)
  (md : measure_measurable mu D).

(** Source for [aer_inner_weight]: blueprint in:finish,
    eq:in:selectedenergy. The factor c is one for the height and
    the square of the radius for the tilt and the reference measure. *)
Lemma aer_inner_weight (f : X -> R) (c A B : R) :
  0 <= c -> (forall x, 0 <= f x) -> inner f A ->
  mass (fun x => c*(a*aer_phi p r (t x)*f x)) B ->
  w*(a*(c*A)) <= B.
Proof.
move=> c0 f0 raw weighted.
have part := @real_total_integral_scale R X _ (measure_restrict_is_measure mm D)
  _ _ (w*a*c) raw.
rewrite !mulrA.
apply: (aer_restricted_minorant mm md part weighted).
- move=> x small.
  rewrite [w*a*c]mulrC [w*a]mulrC -!mulrA.
  exact: (ler_wpM2l c0 (ler_wpM2l a0 (ler_wpM2r (f0 x)
    (aer_phi_inner p r0 (ltW small))))).
move=> x _.
exact (mulr_ge0 c0 (mulr_ge0 (mulr_ge0 a0
  (andP (aer_phi_bounds p r (t0 x))).1) (f0 x))).
Qed.

(** Source for [aer_inner_energy_sum]: blueprint in:finish,
    eq:in:selectedenergy. The term in the radial energy is absent
    from the comparison with the first weight. *)
Lemma aer_inner_energy_sum (B T G J E H d C M : R) :
  r <= 1 -> 0 <= d <= 1 -> 0 <= E -> E <= M*H -> 0 <= H -> 0 <= C ->
  J <= H+d^+2*E ->
  w*(a*B) <= J -> w*(a*(r^+2*T)) <= E ->
  w*(a*(r^+2*G)) <= (1+C)*r^+2*J ->
  a*(B+r^+2*(T+G)) <= (((2+C)*(1+M)+M)/w)*H.
Proof.
move=> r1 /andP[d0 d1] e0 energy h0 c0 j hi ti gi.
have w0 : 0 < w by rewrite exprn_gt0 ?divr_gt0 ?ltr0n.
have je : J <= (1+M)*H.
  rewrite mulrDl mul1r.
  exact (le_trans j (lerD (lexx _) (le_trans (ler_piMl e0
    (exprn_ile1 2 d0 d1)) energy))).
have mh := le_trans e0 energy.
have pos : 0 <= (1+M)*H by rewrite mulrDl mul1r addr_ge0.
have cp := addr_ge0 ler01 c0.
have mul : (1+C)*r^+2*J <= (1+C)*((1+M)*H).
  rewrite -mulrA; apply: (ler_wpM2l cp).
  exact (le_trans (ler_wpM2l (sqr_ge0 _) je) (ler_piMl pos
    (exprn_ile1 2 (ltW r0) r1))).
rewrite [leRHS]mulrAC ler_pdivlMr // [leLHS]mulrC.
rewrite [r^+2*_]mulrDr ![a*(_+_)]mulrDr ![w*(_+_)]mulrDr.
apply: (le_trans (lerD (le_trans hi je)
  (lerD (le_trans ti energy) (le_trans gi mul)))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End InnerWeight.
