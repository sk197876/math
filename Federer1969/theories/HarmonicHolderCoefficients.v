(** Federer (1969), 5.2.5, pp. 539–540. The two centre
    estimates for orders p and p+1 have a common
    coefficient after cancelling the square-root
    factorials in the normalized derivative. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import EuclideanBallVolume RealPower RealPowerDivision RealPowerContinuity
  RealPowerSuccessor RealExponentialUP RealExponentialSealed EllipticCentreEstimate
  HarmonicCentreNumerics.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_holder_prefactor]: the coefficient
    of the local L² norm in a on p. 539 of Federer 5.2.5,
    with C=sqrt(M/c). Twice this coefficient occurs in
    the third displayed inequality on p. 538. *)
Definition harmonic_holder_prefactor (R : realType) m N (C : R) :=
  2*(N.+1%:R)^+N.+2 * (@RealExponential.exponential R 1) *
    (Num.sqrt (euclidean_unit_ball_volume R m))^-1 *
    C^+N.+1 * real_power 2 (m%:R/2).

(** Source for [harmonic_holder_prefactor_nonnegative]:
    the factors of the coefficient on p. 539 of Federer
    5.2.5 are nonnegative. *)
Lemma harmonic_holder_prefactor_nonnegative (R : realType) m N (C : R) :
  0 <= C -> 0 <= harmonic_holder_prefactor m N C.
Proof.
move=> hC.
have hN := exprn_ge0 N.+2 (ler0n R N.+1).
have hE := ltW (real_exponential_positive (RealExponential.laws R) 1).
have hV : 0 <= (Num.sqrt (euclidean_unit_ball_volume R m))^-1.
  by rewrite invr_ge0 sqrtr_ge0.
have hCpower := exprn_ge0 N.+1 hC.
have h2power := @real_power_nonnegative R 2 (m%:R/2).
exact: mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hN) hE) hV)
  hCpower) h2power.
Qed.

(** Source for [harmonic_holder_centre_coefficients]:
    the first and second pointwise bounds of Federer
    5.2.5, p. 539. The extra factor for order p+1 is
    exactly 2 divided by the gap radius. *)
Lemma harmonic_holder_centre_coefficients (R : realType) m N (C s : R) :
  1 <= C -> 0 < s ->
  let A := harmonic_holder_prefactor m N C * real_power s (- (m%:R/2)) in
  elliptic_centre_coefficient m N 0 C s <= A /\
  elliptic_centre_coefficient m N 1 C s <= (2/s)*A.
Proof.
move=> hC hs A.
have hC0 := le_trans ler01 hC.
pose t := (m%:R/2 : R).
pose V := (Num.sqrt (euclidean_unit_ball_volume R m))^-1.
pose E := @RealExponential.exponential R 1.
have hV : 0 <= V by rewrite /V invr_ge0 sqrtr_ge0.
have hE : 0 <= E := ltW (real_exponential_positive (RealExponential.laws R) 1).
have h2 : (0 < (2:R)) by rewrite ltr0n.
have hHalf : 0 < s/2 := divr_gt0 hs h2.
have hRadius : real_power (s/2) (-t) = real_power 2 t * real_power s (-t).
  by rewrite (@real_power_division R s 2 (-t) (ltW hs) h2)
    (@real_power_negative_exponent R 2 t h2) invrK mulrC.
have hRadius1 : real_power (s/2) (-t-1) =
    (2/s)*(real_power 2 t * real_power s (-t)).
  rewrite (@real_power_add_exponents_positive R (s/2) (-t) (-1) hHalf) hRadius.
  by rewrite (@real_power_negative_exponent R (s/2) 1 hHalf)
    (@real_power_one_exponent R (s/2) (ltW hHalf)) invf_div mulrC.
have hBase : (N%:R : R) * (C^+N*(N%:R)^+N) <= (N.+1%:R)^+N.+2 * C^+N.+1.
  have hN : (N%:R : R) <= N.+1%:R by rewrite ler_nat leqnSn.
  have hNN : (N%:R : R) * (N%:R)^+N <= (N.+1%:R)^+N.+2.
    rewrite -exprS.
    apply: le_trans (lerXn2r N.+1 (ler0n R N) (ler0n R N.+1) hN) _.
    apply: ler_weXn2l; by rewrite ?ler1n ?leqnSn.
  have hCp : C^+N <= C^+N.+1 := @ler_weXn2l R C hC N N.+1 (leqnSn N).
  have hOrder : (N%:R : R) * (C^+N*(N%:R)^+N) =
      (N%:R*(N%:R)^+N)*C^+N by ring.
  rewrite hOrder.
  exact: ler_pM (mulr_ge0 (ler0n R N) (exprn_ge0 N (ler0n R N)))
    (exprn_ge0 N hC0) hNN hCp.
have hBase1 : (N%:R : R) * (C^+N.+1*(N.+1%:R)^+N.+1) <=
    (N.+1%:R)^+N.+2 * C^+N.+1.
  have hOrder : (N%:R : R) * (C^+N.+1*(N.+1%:R)^+N.+1) =
      (N%:R*(N.+1%:R)^+N.+1)*C^+N.+1 by ring.
  have hExp : (N.+1%:R : R)^+N.+2 = N.+1%:R*(N.+1%:R)^+N.+1 by rewrite exprS.
  rewrite hOrder hExp.
  have hNat : (N%:R : R) <= N.+1%:R by rewrite ler_nat leqnSn.
  have hScaled := ler_wpM2r (exprn_ge0 N.+1 (ler0n R N.+1)) hNat.
  exact (ler_wpM2r (exprn_ge0 N.+1 hC0) hScaled).
have hP : 0 <= 2*V*E*(real_power 2 t*real_power s (-t)).
  have hScalar := mulr_ge0 (mulr_ge0 (ler0n R 2) hV) hE.
  have hPower := mulr_ge0 (@real_power_nonnegative R 2 t) (@real_power_nonnegative R s (-t)).
  exact (mulr_ge0 hScalar hPower).
have hFA d F : (N%:R : R)*(C^+(N+d)*(((N+d)%N)%:R)^+(N+d)) <=
      (N.+1%:R)^+N.+2*C^+N.+1 ->
    0 <= F ->
    (2*N%:R)*V*(F*(real_power 2 t*real_power s (-t)))*
      (C^+(N+d)*(((N+d)%N)%:R)^+(N+d))*E <= F*A.
  move=> hB hF.
  have h := ler_wpM2l (mulr_ge0 hF hP) hB.
  have hLeft : (2*N%:R)*V*(F*(real_power 2 t*real_power s (-t)))*
      (C^+(N+d)*(((N+d)%N)%:R)^+(N+d))*E =
      (F*(2*V*E*(real_power 2 t*real_power s (-t))))*
        (N%:R*(C^+(N+d)*(((N+d)%N)%:R)^+(N+d))) by ring.
  have hRight : F*A = (F*(2*V*E*(real_power 2 t*real_power s (-t))))*
      ((N.+1%:R)^+N.+2*C^+N.+1).
    rewrite /A /harmonic_holder_prefactor /t /V /E; ring.
  by rewrite hLeft hRight.
split.
- rewrite /elliptic_centre_coefficient subr0 -/t -/V -/E hRadius.
  have hBase0 : (N%:R : R)*(C^+(N+0)*(((N+0)%N)%:R)^+(N+0)) <=
      (N.+1%:R)^+N.+2*C^+N.+1 by rewrite addn0.
  have hFirst := @hFA 0 1 hBase0 ler01.
  by rewrite !mul1r in hFirst.
- rewrite /elliptic_centre_coefficient -/t -/V -/E hRadius1.
  apply: hFA; last exact: divr_ge0 (ler0n R 2) (ltW hs).
  by rewrite addn1.
Qed.
