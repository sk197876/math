(** Federer (1969), 5.2.5, p. 539, with Federer's erratum.
    Substitute the first estimate into the Sobolev sum at
    half the original radius, then bound the sum by its
    common factor times the reciprocal-factorial sum. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerContinuity
  RealPowerNaturalHausdorff RealExponentialSealed HarmonicCentreNumerics.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_centre_taylor_sum]: the estimate
    of the last sum in the proof of Federer 5.2.5, p. 539.
    Here r is half the original radius, d is q-p, C is the
    square root of M/c and K is the common Sobolev factor. *)
Theorem harmonic_centre_taylor_sum (R : realType) (m N d : nat)
    (r C K a : R) :
  0 < r -> 1 <= C -> 0 <= K -> 0 <= a ->
  (\sum_(i < N.+1) K*((i`!)%:R)^-1 * real_power r (i%:R-m%:R/2) *
    ((C*((i+d)%N)%:R)/r)^+(i+d) * a) <=
  K * real_power r (- (m%:R/2) - d%:R) * a *
    (C^+(N+d)*(((N+d)%N)%:R)^+(N+d)) * (@RealExponential.exponential R 1).
Proof.
move=> hr hC hK ha.
have hC0 : 0 <= C := le_trans ler01 hC.
pose W := K * real_power r (- (m%:R/2) - d%:R) * a.
pose L := (N+d)%N.
pose A := W * (C^+L*(L%:R)^+L).
have hW : 0 <= W by rewrite /W !mulr_ge0 ?real_power_nonnegative.
have hA : 0 <= A := mulr_ge0 hW (mulr_ge0 (exprn_ge0 L hC0) (exprn_ge0 L (ler0n R L))).
apply: (@harmonic_centre_factorial_sum_bound R N A _ hA)=> i.
pose j := (i+d)%N.
have hj : (j <= L)%N by rewrite /j /L leq_add2r; exact: ltn_ord i.
have hSplit : ((C*j%:R)/r)^+j = C^+j*(j%:R)^+j*real_power r (-j%:R).
  rewrite !exprMn exprVn real_power_negative_exponent //.
  by rewrite real_power_natural_exponent ?ltW.
have hPower : real_power r (i%:R-m%:R/2) * real_power r (-j%:R) =
    real_power r (- (m%:R/2) - d%:R).
  rewrite -real_power_add_exponents_positive //.
  congr (real_power r _).
  rewrite /j natrD; ring.
have hTerm : K * ((i`!)%:R)^-1 * real_power r (i%:R-m%:R/2) *
    ((C*j%:R)/r)^+j * a = W * (C^+j*(j%:R)^+j) * ((i`!)%:R)^-1.
  rewrite hSplit /W -hPower; ring.
change (K * ((i`!)%:R)^-1 * real_power r (i%:R-m%:R/2) *
  ((C*j%:R)/r)^+j * a <= A * ((i`!)%:R)^-1).
rewrite hTerm /A.
apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
apply: ler_wpM2l; first exact: hW.
apply: (ler_pM (exprn_ge0 j hC0) (exprn_ge0 j (ler0n R j))).
- exact: (@ler_weXn2l R C hC j L hj).
- exact: (@harmonic_self_power_monotone R j L hj).
Qed.
