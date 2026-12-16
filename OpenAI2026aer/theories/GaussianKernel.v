(** OpenAI (2026), Corollary 2.8. The normalised Gaussian
    and its oscillation. See blueprint eq:lt:weighted-scalar. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.
From OpenAI2026aer Require Import GaussianRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianKernel.
Variables (R : realType) (X : metricType R).
Variables (x : X) (s : R).
Local Notation q y := (mdist x y / s).
Local Notation B := (@metric_open_ball R X).
Local Notation C := (@metric_closed_ball R X).
Variable m : nat.
Local Notation r := (aer_gaussian_radius x s).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).

(** Source for [aer_gaussian]: blueprint lt:weightedballs,
    definition of the Gaussian of scale s centred at x. *)
Definition aer_gaussian (y : X) :=
  Z * (s^+m)^-1 * E (-((q y)^+2/2)).

Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_positive]: blueprint lt:weightedballs. *)
Lemma aer_gaussian_positive y : 0 < aer_gaussian y.
Proof.
have pos := real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
apply: mulr_gt0; last exact (real_exponential_positive laws _).
apply: mulr_gt0; last by rewrite invr_gt0 exprn_gt0.
exact (real_power_strictly_positive _ (mulr_gt0 (ltr0n R 2) pos)).
Qed.

(** Source for [aer_gaussian_formula]: blueprint lt:weightedballs.
    Express the normalisation as one real power. *)
Lemma aer_gaussian_formula y :
  aer_gaussian y = pow (2*pi*s^+2) (-(m%:R/2)) *
    E (-(mdist x y)^+2 / (2*s^+2)).
Proof.
have pos := real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
have hp := exprn_gt0 2 sp.
have ep : -((q y)^+2/2) = -(mdist x y)^+2 / (2*s^+2).
  by rewrite exprMn exprVn [(_ * s^+2)^-1]invfM mulNr mulrAC mulrA.
rewrite /aer_gaussian ep (real_power_product _ (ltW (mulr_gt0 (ltr0n R 2) pos)) (ltW hp)).
by rewrite (real_power_negative_exponent _ hp) (real_power_half_natural _ hp) sqrtr_sqr ger0_norm ?ltW.
Qed.

(** Source for [aer_gaussian_comparison]: blueprint
    eq:lt:weighted-scalar. On the fourfold enlargement in
    Lemma 2.5 the exponential changes by a factor at most e
    in either direction from its value at the centre. *)
Theorem aer_gaussian_comparison y z :
  mdist y z <= r y ->
  aer_gaussian y <= E 1 * aer_gaussian z /\
  aer_gaussian z <= E 1 * aer_gaussian y.
Proof.
move=> near.
have diff := aer_gaussian_square_change sp near.
rewrite ler_norml in diff; have /andP[lo hi] := diff.
have pn := mulr_ge0 (real_power_nonnegative (2*pi) (-(m%:R/2)))
  (ltac:(by rewrite invr_ge0 exprn_ge0 ?ltW) : 0 <= (s^+m)^-1).
split; rewrite /aer_gaussian [E 1*_]mulrCA;
  apply: (ler_wpM2l pn); rewrite -(real_exponential_add laws) real_exponential_order;
  by lra.
Qed.
End GaussianKernel.
