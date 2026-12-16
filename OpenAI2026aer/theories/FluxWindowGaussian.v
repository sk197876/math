(** OpenAI (2026), Lemma 6.2. Bounds on the Gaussian over the witness ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowGaussian.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x y : X) (s L : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m y).
Local Notation r := (mdist x y / s).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).

(** Source for [aer_flux_quadratic_dilation]: blueprint eq:pk:flux-upper.
    The estimate at twice the scale pays for the second
    moment of the horizontal variable. *)
Lemma aer_flux_quadratic_dilation : 0 < s ->
    G s*(1+r^+2) <= C* G (2* s).
Proof.
move=> sp.
have z : (0:R)* s <= mdist x y by rewrite mul0r mdist_ge0.
have h := @aer_excess_quadratic_tail R m x 0 s (lexx _) sp y z.
by rewrite expr0n /= mul0r oppr0 (real_exponential_zero laws) mulr1 in h.
Qed.

(** Source for [aer_flux_quadratic_far]: blueprint eq:pk:flux-lower.
    A cube containing the witness ball loses at most
    the tenth power of L in the same comparison. *)
Lemma aer_flux_quadratic_far : 0 < s -> 0 < L -> 1 <= Lg L ->
    M* s <= mdist x y -> G s*(1+r^+2) <= C/L^+10* G (2* s).
Proof.
move=> sp lp big far.
have [one _ eqn] := aer_flux_window_size lp big.
have h := @aer_excess_quadratic_tail R m x M s (le_trans ler01 one) sp y far.
by rewrite eqn in h.
Qed.

(** Source for [aer_flux_window_floor]: blueprint eq:pk:moment-dilation.
    Throughout the enlarged ball the weight at the
    original scale is bounded below by a fixed power
    of L times its value at the centre. *)
Lemma aer_flux_window_floor (A : R) (j : nat) :
    0 < s -> 0 < L -> 1 <= Lg L -> 0 <= A ->
    40* A^+2 <= j%:R -> mdist x y <= A* M* s ->
    P/s^+m*(L^+j)^-1 <= G s.
Proof.
move=> sp lp big an size near.
have [one sq _] := aer_flux_window_size lp big.
have rn := divr_ge0 (mdist_ge0 x y) (ltW sp).
have le : r <= A* M by rewrite ler_pdivrMr.
have bound := lerXn2r 2 rn (le_trans rn le) le.
rewrite [(A*M)^+2]exprMn sq in bound.
have h : r^+2/2 <= j%:R* Lg L.
  apply: le_trans _ (ler_wpM2r (le_trans ler01 big) size).
  by lra.
rewrite /aer_gaussian.
apply: (ler_wpM2l (ltW (aer_gaussian_prefactor_positive m sp))).
rewrite -[L in (L^+j)^-1](real_exponential_logarithm laws lp)
  -real_exponential_natural_multiple -real_exponential_negative_inverse.
by rewrite real_exponential_order lerN2.
Qed.
End FluxWindowGaussian.
