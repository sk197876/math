(** Federer (1969), 5.2.5, p. 540. Express the exact
    derivative-growth coefficient as a fixed prefactor
    times a geometric factor and the order factorial. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import EuclideanBallVolume RealPower RealPowerDivision RealPowerContinuity
  RealPowerSuccessor RealPowerNaturalHausdorff RealExponentialUP RealExponentialSealed
  EllipticCentreEstimate HarmonicCentreNumerics.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_growth_prefactor]: the factors
    independent of q in the last display of Federer 5.2.5,
    p. 540, with s the gap of the two radii. *)
Definition harmonic_growth_prefactor (R : realType) m N (C s : R) :=
  N%:R*(Num.sqrt (euclidean_unit_ball_volume R m))^-1 * (N`!)%:R *
  (2*(@RealExponential.exponential R 1))^+N.+1 * C^+N * real_power (2/s) (m%:R/2).

(** Source for [harmonic_growth_base]: the geometric
    factor of q in the last display of Federer 5.2.5,
    p. 540. *)
Definition harmonic_growth_base (R : realType) (C s : R) :=
  (2*(@RealExponential.exponential R 1))*C*(2/s).

(** Source for [harmonic_growth_coefficients_nonnegative]:
    the growth factors in Federer 5.2.5, p. 540, are
    nonnegative for the original positive radii and C. *)
Lemma harmonic_growth_coefficients_nonnegative (R : realType) m N (C s : R) :
  0 <= C -> 0 < s ->
  0 <= harmonic_growth_prefactor m N C s /\ 0 <= harmonic_growth_base C s.
Proof.
move=> hC hs.
have hE : 0 <= @RealExponential.exponential R 1 :=
  ltW (real_exponential_positive (RealExponential.laws R) 1).
have hE2 := mulr_ge0 (ler0n R 2) hE.
have hD : 0 <= 2/s := divr_ge0 (ler0n R 2) (ltW hs).
have hV : (0 <= (Num.sqrt (euclidean_unit_ball_volume R m))^-1).
  by rewrite invr_ge0 sqrtr_ge0.
split.
- have hFactorial := mulr_ge0 (mulr_ge0 (ler0n R N) hV) (ler0n R N`!).
  have hGrowth := mulr_ge0 (mulr_ge0 hFactorial (exprn_ge0 N.+1 hE2)) (exprn_ge0 N hC).
  exact (mulr_ge0 hGrowth (@real_power_nonnegative R (2/s) (m%:R/2))).
- exact (mulr_ge0 (mulr_ge0 hE2 hC) hD).
Qed.

(** Source for [harmonic_centre_coefficient_growth]:
    the numerical step from the second centre estimate
    to the analytic growth bound in Federer 5.2.5,
    p. 540. The coefficient is the printed one. *)
Lemma harmonic_centre_coefficient_growth (R : realType) m N q (C s : R) :
  0 <= C -> 0 < s ->
  elliptic_centre_coefficient m N q C s <=
    harmonic_growth_prefactor m N C s * (harmonic_growth_base C s)^+q * (q`!)%:R.
Proof.
move=> hC hs.
pose t := (m%:R/2 : R).
pose V := (Num.sqrt (euclidean_unit_ball_volume R m))^-1.
pose E := @RealExponential.exponential R 1.
pose D := 2/s.
have hV : 0 <= V by rewrite /V invr_ge0 sqrtr_ge0.
have hE : 0 <= E := ltW (real_exponential_positive (RealExponential.laws R) 1).
have hTwo : (0 < (2 : R)) by rewrite ltr0n.
have hHalf : 0 < s/2 := divr_gt0 hs hTwo.
have hD : 0 < D := divr_gt0 hTwo hs.
have hR : real_power (s/2) (-t-q%:R) = real_power D t * D^+q.
  rewrite -opprD (@real_power_negative_exponent R (s/2) (t+q%:R) hHalf).
  rewrite -(@real_power_inverse_base R (s/2) (t+q%:R) hHalf) invf_div -/D.
  by rewrite (@real_power_add_exponents_positive R D t q%:R hD)
    (@real_power_natural_exponent R D q (ltW hD)).
pose K := (2*N%:R)*V*(real_power D t*D^+q)*C^+(N+q)*E.
have hK : 0 <= K.
  have hNV := mulr_ge0 (mulr_ge0 (ler0n R 2) (ler0n R N)) hV.
  have hR0 := mulr_ge0 (@real_power_nonnegative R D t) (exprn_ge0 q (ltW hD)).
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 hNV hR0) (exprn_ge0 (N+q)%N hC)) hE).
have h := ler_wpM2l hK (@harmonic_shifted_factorial_bound R N q).
have hL : elliptic_centre_coefficient m N q C s =
    K*((((N+q)%N)%:R : R)^+(N+q)).
  rewrite /elliptic_centre_coefficient /K -/t -/V -/E hR; ring.
have hEq : K*((2*E)^+(N+q)*(N`!)%:R*(q`!)%:R) =
    harmonic_growth_prefactor m N C s*(harmonic_growth_base C s)^+q*(q`!)%:R.
  rewrite /K /harmonic_growth_prefactor /harmonic_growth_base -/D -/E -/V -/t.
  rewrite !exprD !exprMn !exprS; ring.
by rewrite hL -hEq.
Qed.
