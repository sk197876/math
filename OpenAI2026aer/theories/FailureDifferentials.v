(** OpenAI (2026), Lemma 7.2. The inequalities for positive regularised height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureDifferentials.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (m u P N w v h : R).

(** Source for [aer_failure_differentials]: blueprint eq:ce:limitidentities.
    Divide by the height augmented by a positive constant.
    Allow the same positive error u in the four comparisons.
    The rates v and h use the outward logarithmic derivative. *)
Record aer_failure_differentials : Prop := {
  aer_failure_dimension : 0 <= m;
  aer_failure_precision : 0 <= u <= 1/100;
  aer_failure_energy_nonnegative : 0 <= N;
  aer_failure_radial_nonnegative : 0 <= w;
  aer_failure_signed_rate : 2* P <= N+u;
  aer_failure_normal_rate : N <= w+u;
  aer_failure_horizontal_rate : 2* P-N+w^+2-u <= v;
  aer_failure_height_rate : -m <= h <= 2* N+u
}.

(** Source for [aer_failure_comparison]: blueprint eq:ce:limitfrequency.
    The absolute bound in the estimates of Section 8 can
    depend on the point. Its coefficient does not enter
    the comparison on a bounded interval of quotients. *)
Lemma aer_failure_comparison :
  aer_failure_differentials ->
  aer_reduced_frequency_estimates m (1+`|P|) u 0 0 P N w v h.
Proof.
move=> [mn /andP[un small] nn wn sn ne hz /andP[lo hi]].
have pn := normr_ge0 P.
have cost := mulr_ge0 un (addr_ge0 wn nn).
have price := mulr_ge0 pn nn.
constructor=> //; rewrite ?mul0r ?addr0 ?subr0; try by apply/andP; split.
all: lra.
Qed.

(** Source for [aer_failure_negative]: blueprint eq:ce:limitfrequency.
    A lower bound on h suffices on the negative part of P. *)
Lemma aer_failure_negative :
    aer_failure_differentials -> P <= -1 ->
    (m+5)* P < v-P* h.
Proof.
move=> [_ /andP[_ small] _ wn _ nw lower /andP[mh _]] neg.
have negp : 0 <= -P by lra.
have term := ler_wpM2l negp mh.
have sq := sqr_ge0 (w-1/2).
by rewrite expr2 in sq lower; lra.
Qed.

(** Source for [aer_failure_positive]: blueprint eq:ce:limitfrequency.
    Above one the lower bound for the derivative is uniform
    once the precision has been chosen for the upper barrier. *)
Lemma aer_failure_positive B :
    aer_failure_differentials -> 1 <= P <= B ->
    3072* u* B <= 1 -> -(1/2) <= v-P* h.
Proof.
move=> diff /andP[one bound] pay.
have un := (andP (aer_failure_precision diff)).1.
have le := aer_moderate_frequency_derivative (aer_failure_comparison diff)
  one (ltac:(by rewrite mul0r)) (ltac:(by rewrite !mul0r)).
have price := ler_wpM2l un bound.
by lra.
Qed.

(** Source for [aer_failure_combination]: blueprint eq:ce:limitfrequency.
    Estimate the logarithm of the height minus twice P.
    The two terms containing the radial energy cancel. *)
Lemma aer_failure_combination B :
    aer_failure_differentials -> `|P| <= B ->
    h-2*(v-P* h) <= 12+2* aer_energy_constant m B.
Proof.
move=> diff bound.
have freq := aer_failure_comparison diff.
have upper := aer_bounded_height_derivative freq.
have lower := aer_integral_energy_derivative freq bound (ltac:(by rewrite mul0r; lra)).
by lra.
Qed.
End FailureDifferentials.
