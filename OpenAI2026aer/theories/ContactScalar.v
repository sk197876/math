(** OpenAI (2026), Lemma 4.1. The one-dimensional Gaussian
    and its spatial and scale derivatives. The factor involving
    π will be inserted after taking the product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Scalar.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_contact_bell]: blueprint ct:new-periodised.
    The exponential part of the one-dimensional Gaussian. *)
Definition aer_contact_bell (u : R) := E (-(u^+2/2)).
Local Notation W := aer_contact_bell.

(** Source for [aer_contact_scalar]: blueprint ct:new-periodised.
    Scale by s in the argument and in the density. *)
Definition aer_contact_scalar (x s : R) := s^-1 * W (x/s).
Local Notation G := aer_contact_scalar.

(** Source for [aer_contact_scalar_first]: blueprint ct:new-periodised.
    The first derivative in the spatial variable. *)
Definition aer_contact_scalar_first (x s : R) := -(x/s) / s * G x s.
Local Notation U := aer_contact_scalar_first.

(** Source for [aer_contact_scalar_second]: blueprint ct:new-periodised.
    The second derivative in the spatial variable. *)
Definition aer_contact_scalar_second (x s : R) :=
  ((x/s)^+2 - 1) * (s^-1)^+2 * G x s.
Local Notation V := aer_contact_scalar_second.

(** Source for [aer_contact_bell_derivative]: blueprint ct:new-periodised.
    The derivative of the Gaussian of unit scale. *)
Lemma aer_contact_bell_derivative (x : R) : D W x (-x * W x).
Proof.
have dx := real_curve_derivative_scale (-2^-1)
  (real_curve_power_actual_derivative x 2).
have eq : (fun y : R => -2^-1 * y^+2) = (fun y => -(y^+2/2)).
  by apply: funext=> y; rewrite mulNr mulrC.
have val : -2^-1 * (2%:R * x^+1) = -x by field.
rewrite eq /= val in dx.
exact: real_curve_derivative_compose dx
  (real_curve_derivative_from_differential
    (real_exponential_coefficient_differential (-(x^+2/2)))).
Qed.

(** Source for [aer_contact_bell_continuous]: blueprint ct:new-periodised.
    The exponential factor is continuous everywhere. *)
Lemma aer_contact_bell_continuous : continuous (W : line -> line).
Proof.
move=> x; exact (real_derivative_continuous_at (aer_contact_bell_derivative x)).
Qed.

Local Lemma ratio (x s : R) : D (fun y => y/s) x s^-1.
Proof.
have eq : (fun y => y/s) = (fun y => s^-1 * y).
  by apply: funext=> y; rewrite mulrC.
by rewrite eq; exact: scalar_slope_actual_derivative.
Qed.

(** Source for [aer_contact_scalar_dx]: blueprint ct:new-periodised.
    Differentiate in x at fixed scale. *)
Lemma aer_contact_scalar_dx (x s : R) : D (fun y => G y s) x (U x s).
Proof.
have h := real_curve_derivative_scale s^-1
  (real_curve_derivative_compose (ratio x s) (aer_contact_bell_derivative (x/s))).
have eq : s^-1 * (s^-1 * (-(x/s) * W (x/s))) = U x s.
  rewrite /U /G; ring.
by rewrite eq in h.
Qed.

(** Source for [aer_contact_scalar_dxx]: blueprint ct:new-periodised.
    The second derivative is a quadratic polynomial times G. *)
Lemma aer_contact_scalar_dxx (x s : R) : D (fun y => U y s) x (V x s).
Proof.
have dx := real_curve_derivative_scale (-s^-1) (ratio x s).
have eq : (fun y => -s^-1 * (y/s)) = (fun y => -(y/s)/s).
  by apply: funext=> y; rewrite !mulNr [s^-1 * _]mulrC.
rewrite eq in dx.
have h := real_curve_derivative_product dx (aer_contact_scalar_dx x s).
have val : -s^-1 * s^-1 * G x s + -(x/s)/s * U x s = V x s.
  rewrite /V /U; ring.
by rewrite val in h.
Qed.

(** Source for [aer_contact_scalar_dt]: blueprint ct:new-periodised.
    The derivative in scale equals s times the second
    derivative in space. *)
Lemma aer_contact_scalar_dt (x s : R) :
    0 < s -> D (G x) s (s * V x s).
Proof.
move=> sp.
have ds := real_curve_reciprocal_actual_derivative (lt0r_neq0 sp).
have h := real_curve_derivative_product ds
  (real_curve_derivative_compose (real_curve_derivative_scale x ds)
    (aer_contact_bell_derivative (x/s))).
have val : -((s^-1)^+2) * W (x/s) +
    s^-1 * (x * -((s^-1)^+2) * (-(x/s) * W (x/s))) = s * V x s.
  rewrite /V /G; by field; rewrite (gt_eqF sp).
by rewrite val in h.
Qed.

(** Source for [aer_contact_scalar_even]: blueprint ct:new-periodised.
    The scalar Gaussian is even. *)
Lemma aer_contact_scalar_even (x s : R) : G (-x) s = G x s.
Proof. by rewrite /G /W mulNr sqrrN. Qed.

(** Source for [aer_contact_scalar_positive]: blueprint ct:new-periodised.
    The Gaussian is positive for every positive scale. *)
Lemma aer_contact_scalar_positive (x s : R) : 0 < s -> 0 < G x s.
Proof.
move=> sp; apply: mulr_gt0; first by rewrite invr_gt0.
exact (real_exponential_positive laws _).
Qed.

(** Source for [aer_contact_scalar_order]: blueprint ct:new-periodised.
    On the positive ray the Gaussian decreases with distance. *)
Lemma aer_contact_scalar_order (x y s : R) :
    0 < s -> 0 <= x -> x <= y -> G y s <= G x s.
Proof.
move=> sp xp xy.
have ip : 0 <= s^-1 by rewrite invr_ge0 (ltW sp).
have xx := ler_wpM2r ip xy.
have cmp := lerXn2r 2 (mulr_ge0 xp ip)
  (mulr_ge0 (le_trans xp xy) ip) xx.
rewrite /G /W.
apply: (ler_wpM2l ip).
by rewrite leNgt (real_exponential_strict_order laws) ltrN2 -leNgt
  ler_pM2r ?invr_gt0 //.
Qed.

(** Source for [aer_contact_scalar_zero]: blueprint ct:new-periodised.
    The value at zero is the reciprocal of the scale. *)
Lemma aer_contact_scalar_zero (s : R) : G 0 s = s^-1.
Proof.
by rewrite /G /W mul0r expr0n /= mul0r oppr0 (real_exponential_zero laws) mulr1.
Qed.
End Scalar.
