(** OpenAI (2026), Proposition 4.3. A primitive for
    the error in the comparison along a vertical interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.
From OpenAI2026aer Require Import InwardCalculus ContactPotential InwardBarrier RadialDifferentiation
  SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitWeight.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation eps := (@aer_separation_epsilon R).
Local Notation env := (@aer_separation_envelope R).

Variables (J T : R) (i : nat).
Local Notation b := (J*i.+1%:R*L T-T).

(** Source for [aer_near_hit_weight]: blueprint
    eq:ct:nearhit-cost. Up to the factor p this is the
    envelope multiplied by the square of the radius. *)
Definition aer_near_hit_weight (p r : R) :=
  p*E b*E (-(eps T)*L r).
Local Notation W := aer_near_hit_weight.

(** Source for [aer_near_hit_weight_value]: blueprint
    eq:ct:nearhit-cost and eq:ct:motion-budget. *)
Lemma aer_near_hit_weight_value (p r : R) :
  0 < r -> W p r = p*(r^+2*env J T i r).
Proof.
move=> rp.
have sq : r^+2 = E (2*L r).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws rp).
rewrite /W /env sq -mulrA -!(real_exponential_add laws).
by congr (p*E _); ring.
Qed.

(** Source for [aer_near_hit_weight_derivative]: blueprint
    eq:ct:nearhit-cost. Differentiating removes the factor
    1/epsilon when p is chosen as the error divided by epsilon. *)
Lemma aer_near_hit_weight_derivative (p r : R) :
  0 < r -> D (W p) r (-(p*eps T)*r*env J T i r).
Proof.
move=> rp.
have id : D (fun t => t) r 1.
  have linear := scalar_slope_actual_derivative 1 r.
  by rewrite (funext (fun t : R => mul1r t)) in linear.
have dlog := aer_logarithmic_derivative id rp.
have d := real_curve_derivative_compose dlog
  (aer_inward_exponential_derivative (-eps T) (L r)).
have dr := real_curve_derivative_scale (p*E b) d.
have eqn : p*E b*(1/r*(-eps T * E (-eps T*L r))) =
    (-eps T)*(W p r)/r by rewrite /W; ring.
rewrite eqn (aer_near_hit_weight_value p rp) in dr.
have simp : (-eps T)*(p*(r^+2*env J T i r))/r =
    -(p*eps T)*r*env J T i r by field; rewrite (gt_eqF rp).
by rewrite simp in dr.
Qed.

(** Source for [aer_near_hit_ratio_bound]: blueprint
    eq:ct:nearhit-cost. This bound allows every pair of
    radii with ratio at most T. *)
Lemma aer_near_hit_ratio_bound (s v : R) :
  0 < s -> 0 < v -> v <= T*s ->
  1 <= L T -> (L T)^+201 <= T ->
  eps T*(L v-L s) <= 1.
Proof.
move=> sp vp near x1 power.
have tp := lt_le_trans (exprn_gt0 _ (lt_le_trans ltr01 x1)) power.
have ratio : L v-L s <= L T.
  by rewrite -real_logarithm_ratio // real_logarithm_order
    ?divr_gt0 // ler_pdivrMr.
have ep := divr_ge0 (exprn_ge0 60 (le_trans ler01 x1)) (ltW tp).
apply: (le_trans (ler_wpM2l ep ratio)).
rewrite /eps -mulrA [T^-1 * _]mulrC mulrA ler_pdivrMr // mul1r
  [(L T)^+60*_]mulrC -exprS.
exact (le_trans (ler_weXn2l x1 (ltac:(by []) : (61 <= 201)%N)) power).
Qed.

(** Source for [aer_near_hit_weight_bound]: blueprint
    eq:ct:nearhit-cost. The bound is uniform in the generation
    and in the two radii. *)
Theorem aer_near_hit_weight_bound (p s v : R) :
  0 <= p -> 0 < s -> 0 < v -> v <= T*s ->
  1 <= L T -> (L T)^+201 <= T ->
  W p s <= p*E 1*(v^+2*env J T i v).
Proof.
move=> pp sp vp near x1 power.
rewrite -(aer_near_hit_weight_value (p*E 1) vp) /W.
have pos := ltW (real_exponential_positive laws b).
have ord : p*E 1*E b = p*E b*E 1 by ring.
rewrite ord.
rewrite -[leRHS]mulrA.
apply: (ler_wpM2l (mulr_ge0 pp pos)).
rewrite -(real_exponential_add laws) real_exponential_order.
by have := aer_near_hit_ratio_bound sp vp near x1 power; nra.
Qed.
End NearHitWeight.
