(** OpenAI (2026), Lemma 2.9. The Gaussian and its logarithmic
    derivative outside the working ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerContinuity.
From OpenAI2026aer Require Import ExponentialRemainder GaussianKernel GaussianDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianTail.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_gaussian_polynomial_tail]: blueprint eq:lt:chart-tail.
    Use one half of the exponential to bound the polynomial. *)
Lemma aer_gaussian_polynomial_tail (r w : R) :
  0 <= w -> w <= r -> E (-(r/2))*(1+r) <= 5 * E (-(w/4)).
Proof.
move=> wn wr.
have rn := le_trans wn wr.
have fourth : (0 : R) < 4^-1 by rewrite invr_gt0.
have le := @aer_exponential_moment R 1 _ _ isT fourth rn.
rewrite !expr1 mul1r invrK mulrC [4^-1*r]mulrC in le.
have small : E (-(r/4)) <= 1.
  rewrite -[leRHS](real_exponential_zero laws) real_exponential_order oppr_le0.
  by rewrite divr_ge0.
have low : E (-(r/4))*(1+r) <= 5 by rewrite mulrDr mulr1; lra.
have half : -(r/2) = -(r/4) + -(r/4) by field.
rewrite half (real_exponential_add laws) mulrAC.
apply: (ler_pM _ _ low); last by rewrite real_exponential_order lerN2 ler_pM2r.
- exact (mulr_ge0 (ltW (real_exponential_positive laws _)) (addr_ge0 ler01 rn)).
exact (ltW (real_exponential_positive laws _)).
Qed.
Variables (m : nat) (h s : R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (real_power (2*pi) (-(m%:R/2))).
Local Notation c := (Z * (s^+m)^-1).

(** Source for [aer_gaussian_tail]: blueprint eq:lt:chart-tail.
    The factor five works for both the Gaussian and its product
    with one plus the square of the normalised distance. *)
Definition aer_gaussian_tail :=
  c * (5 * E (-((h/s)^+2 / 4))).

Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_prefactor_positive]: blueprint
    eq:lt:chart-tail. *)
Lemma aer_gaussian_prefactor_positive : 0 < c.
Proof.
have pos := real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
apply: mulr_gt0; last by rewrite invr_gt0 exprn_gt0.
exact (real_power_strictly_positive _ (mulr_gt0 (ltr0n R 2) pos)).
Qed.

(** Source for [aer_gaussian_tail_positive]: blueprint eq:lt:chart-tail. *)
Lemma aer_gaussian_tail_positive : 0 < aer_gaussian_tail.
Proof.
exact (mulr_gt0 aer_gaussian_prefactor_positive
  (mulr_gt0 (ltr0n R 5) (real_exponential_positive laws _))).
Qed.

Variables (X : metricType R) (x : X).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation r y := ((mdist x y/s)^+2).
Hypothesis hn : 0 <= h.

(** Source for [aer_gaussian_quadratic_tail]: blueprint eq:lt:chart-tail,
    with the polynomial used in both errors of Lemma 2.9. *)
Lemma aer_gaussian_quadratic_tail (y : X) :
  h <= mdist x y -> G y * (1 + r y) <= aer_gaussian_tail.
Proof.
move=> far.
have w : (h/s)^+2 <= r y.
  have hn0 := divr_ge0 hn (ltW sp).
  have dn0 := divr_ge0 (le_trans hn far) (ltW sp).
  have ip : 0 < s^-1 by rewrite invr_gt0.
  exact (lerXn2r 2 hn0 dn0 (ler_wpM2r (ltW ip) far)).
rewrite /aer_gaussian -mulrA.
exact (ler_wpM2l (ltW aer_gaussian_prefactor_positive)
  (aer_gaussian_polynomial_tail (sqr_ge0 _) w)).
Qed.

(** Source for [aer_gaussian_kernel_tail]: blueprint eq:lt:chart-tail,
    without differentiation. *)
Lemma aer_gaussian_kernel_tail (y : X) :
  h <= mdist x y -> G y <= aer_gaussian_tail.
Proof.
move=> far; apply: (le_trans _ (aer_gaussian_quadratic_tail far)).
apply: ler_peMr (ltW (aer_gaussian_positive x m sp y)) _.
by rewrite lerDl sqr_ge0.
Qed.

(** Source for [aer_gaussian_rate_tail]: blueprint eq:lt:chart-tail,
    with one logarithmic derivative. *)
Lemma aer_gaussian_rate_tail (y : X) :
  h <= mdist x y ->
  `|@aer_gaussian_rate R X x m s y| <= (1+m%:R)*aer_gaussian_tail.
Proof.
move=> far.
have gp := aer_gaussian_positive x m sp y.
rewrite /aer_gaussian_rate normrM (gtr0_norm gp).
apply: (le_trans _ (ler_wpM2l (addr_ge0 ler01 (ler0n R m))
  (aer_gaussian_quadratic_tail far))).
rewrite [G y * _]mulrC [leRHS]mulrA.
apply: (ler_wpM2r (ltW gp)).
apply: (le_trans (ler_normB _ _)).
rewrite ger0_norm ?sqr_ge0 // ger0_norm ?ler0n //.
have rn := sqr_ge0 (mdist x y / s).
have mn := ler0n R m.
nra.
Qed.
End GaussianTail.
