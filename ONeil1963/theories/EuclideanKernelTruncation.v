(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. Split the
    Euclidean order-one kernel at a positive radius. Integrate the
    inner portion and bound the outer portion pointwise. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerMetric InnerNorm EssentialKernelRadialPowerIntegral SummableRealFunctionUP
  MeasureIntegralUP RealPower RealPowerContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanKernelTruncation.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation d := ((m%:R-1):R).
Local Notation kernel x := (real_power (N x) (1-m%:R)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).

Lemma oneil_2_6_order_one_kernel_near_integral (r : R) :
  (0 < m)%N -> 0 < r ->
  is_measure_integral Leb (real_total_integrand (near r))
    (m%:R*euclidean_unit_ball_volume R m*r)%:E.
Proof.
move=> m0 r0.
have exponent : (m%:R+(1-m%:R):R) = 1 by ring.
have value := @essential_kernel_ball_power_integral R m (1-m%:R) r m0
  (ltac:(by rewrite exponent; exact: ltr01)) r0.
by rewrite exponent invr1 mul1r real_power_one_exponent ?ltW in value.
Qed.

Lemma oneil_2_6_order_one_kernel_far_bound (x : E) (r : R) :
  (1 < m)%N -> 0 < r ->
  0 <= kernel x-near r x <= real_power r (1-m%:R).
Proof.
move=> m1 r0.
rewrite /essential_kernel_ball_power_integrand.
case: ifP=> [inside|outside]; first by rewrite subrr lexx real_power_nonnegative.
rewrite subr0 real_power_nonnegative /=.
have d0 : 0 < d by rewrite subr_gt0 ltr1n.
have neg_d : (1-m%:R : R) = -d by rewrite opprB.
case: (eqVneq x 0)=> [->|nonzero].
- by rewrite inner_norm0 neg_d real_power_zero_base ?oppr_eq0 ?gt_eqF // real_power_nonnegative.
have Nx0 : 0 < N x by rewrite inner_norm_gt0.
have rx : r <= N x.
  by case: (leP r (N x))=> // xr; move: outside; rewrite Nx0 (ltW xr).
have rpow := @real_power_strictly_positive R r d r0.
have xpow := @real_power_strictly_positive R (N x) d Nx0.
rewrite neg_d !real_power_negative_exponent // (@lef_pV2 R _ _ xpow rpow).
exact: (@real_power_monotone R r (N x) d (ltW r0) rx d0).
Qed.

End EuclideanKernelTruncation.
