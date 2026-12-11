(** Allard (1972), proof of 5.1(1), p. 445.
    Apply the product and chain rules to the actual derivative
    of the primitive of the logarithmic rate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP RealCurvePolynomialDerivatives
  RealPower RealPowerSuccessor RealPowerNaturalHausdorff RealExponentialUP RealExponentialSealed
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardRadialIntegratingFactor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialFactorDerivative.
Variables (R : realType) (k : nat).
Local Notation S := (real_line_metric R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Variables (r s : R) (u rate : S -> R).

Definition allard_radial_factor (t : S) : R :=
  real_power t (- (k.+1%:R : R)) * exp (u t).

Lemma allard_radial_weighted_factor (t : S) :
  0 < t -> t * allard_radial_factor t = real_power t (- (k%:R : R)) * exp (u t).
Proof.
move=> t0.
have h := @real_power_add_exponents_positive R t 1 (- (k.+1%:R : R)) t0.
have exponents : (1 - k.+1%:R : R) = - k%:R by rewrite -addn1 natrD natr1; ring.
rewrite exponents (real_power_one_exponent (ltW t0)) in h.
by rewrite /allard_radial_factor mulrA -h.
Qed.

Theorem allard_radial_weighted_factor_derivative :
  0 < r ->
  measure_almost_everywhere_on lambda [set t : S | (r <= t) && (t <= s)]
    [set t : S | has_real_curve_derivative u t (rate t)] ->
  measure_almost_everywhere_on lambda [set t : S | (r <= t) && (t <= s)]
    [set t : S | has_real_curve_derivative (fun x => x * allard_radial_factor x) t
      ((t * allard_radial_factor t) * (rate t-k%:R/t))].
Proof.
move=> r0 ae_u.
apply: (@measure_null_subset R S lambda (@lebesgue_scalar_is_measure R) _ _ _ ae_u).
move=> t [in_segment no_derivative]; split; first exact: in_segment.
move=> has_derivative; apply: no_derivative.
have /andP [rt _] := in_segment.
have t0 : 0 < t := lt_le_trans r0 rt.
have norm_diff := @real_curve_derivative_full_differential R u t (rate t) has_derivative.
have point_diff := @allard_radial_integrating_factor_derivative R k setT u t (rate t) t0 norm_diff.
have real_diff := real_curve_derivative_from_differential point_diff.
change (has_real_curve_derivative (fun x => x * allard_radial_factor x) t
  ((t * allard_radial_factor t) * (rate t-k%:R/t))).
rewrite (allard_radial_weighted_factor t0).
move=> e e0.
have [d [d0 estimate]] := real_diff e e0.
exists (Num.min d t); split; first by rewrite lt_min d0 t0.
move=> h /andP [h0 hsmall].
have /andP [hd ht] : (`|h| < d) && (`|h| < t).
  by move: hsmall; rewrite lt_min.
have th0 : 0 < t+h.
  have /andP [h_lower _] : (- `|h| <= h) && (h <= `|h|).
    by rewrite -ler_norml.
  lra.
have bound := estimate h (introT andP (conj h0 hd)).
rewrite (allard_radial_weighted_factor th0) (allard_radial_weighted_factor t0).
exact: bound.
Qed.

End RadialFactorDerivative.
