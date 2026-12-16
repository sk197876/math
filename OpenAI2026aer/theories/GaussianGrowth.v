(** OpenAI (2026), Corollary 2.8. Summation of the Gaussian
    integrals on the admissible part of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit.

From Federer Require Import MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds.

From OpenAI2026aer Require Import WeightedBounds GaussianKernel GaussianDecay GaussianAnnulus.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanInnerProduct
  InnerMetric TopologicalBorel BorelFunctionUP RealExponentialUP RealExponentialSealed.

From Federer Require Import MeasureFiniteUnionBound MeasureSplit BorelFamilyBasic
  RealPower RealExponentialLaws CircularTrigonometryUP CircularTrigonometrySealed
  RealTrigonometryUP GeometricPowerBounds RealFiniteDensityIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope card_scope.

Section GaussianGrowth.
Variables (R : realType) (X : metricType R) (x : X) (s : R) (m : nat).
Local Notation G := (aer_gaussian x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).
Local Notation B t := (@metric_open_ball R X x (t*s)).
Variable mu : set X -> \bar R.
Local Notation wt := (measure_with_density mu (real_total_integrand G)).
Hypotheses (sp : 0 < s) (mm : is_measure mu)
  (bm : forall A, borel_set A -> measure_measurable mu A).
Variables (A J T C : R).
Local Notation cut t := (Num.min t T).
Hypotheses (an : 0 <= A) (jp : 0 < J) (t1 : 1 <= T)
  (growth : forall t, 1 <= t <= T -> (mu (B t) <= (A * pow t J * s^+m)%:E)%E)
  (decay : forall t : R, 1 <= t -> E (-(t^+2/2)) * pow (2*t) J <= C/t).

(** Source for [aer_gaussian_partial_sum]: blueprint
    eq:lt:polynomial-dilation. Sum up to the smaller of the
    dyadic outer radius and the last admissible radius. *)
Lemma aer_gaussian_partial_sum (i : nat) :
  (wt (B (cut (2^+i)%R)) <= (Z*A*(1+2*C-2*C/2^+i))%:E)%E.
Proof.
have pos y := ltW (aer_gaussian_positive x m sp y).
have mw := measure_with_density_is_measure mm (real_total_nonnegative_almost mm pos).
elim: i=> [|i ih].
- rewrite !expr0 (min_idPl t1) divr1 addrK mulr1.
  exact (aer_gaussian_core sp mm bm t1 growth).
pose t := (2:R)^+i.
have ht : 1 <= t by rewrite /t exprn_ege1 // ler1n.
have tp := lt_le_trans ltr01 ht.
have inc : B (cut (2*t)) `<=` B (cut t) `|` (B (cut (2*t)) `\` B t).
  move=> y hy; case: (pselect (B t y))=> h.
  - left.
    have more : cut (2*t) <= T by rewrite ge_min lexx orbT.
    have low := lt_le_trans hy (ler_wpM2r (ltW sp) more).
    by case: (leP t T).
  by right; split.
have high := le_trans (measure_binary_cover mw inc)
  (leeD ih (aer_gaussian_shell sp mm bm an jp t1 growth decay ht)).
rewrite !exprS.
apply: (le_trans high).
rewrite -EFinD lee_fin le_eqVlt; apply/orP; left; apply/eqP.
by rewrite /t; field; rewrite gt_eqF ?exprn_gt0.
Qed.
(** Source for [aer_gaussian_sum_bound]: blueprint
    eq:lt:polynomial-dilation. The coefficient is independent
    of the last admissible scale. *)
Theorem aer_gaussian_sum_bound : 0 < C ->
  (wt (B T) <= (Z*(1+2*C)*A)%:E)%E.
Proof.
move=> cp.
have [i hi] := geometric_powers_unbounded T (ltac:(by rewrite ltr1n) : 1 < (2:R)).
have bound := aer_gaussian_partial_sum i.
rewrite (min_idPr (ltW hi)) in bound.
apply: (le_trans bound); rewrite lee_fin [Z*(1+2*C)*A]mulrAC.
apply: (ler_wpM2l (mulr_ge0 (ltW (aer_gaussian_factor_positive R m)) an)).
have nn := divr_ge0 (mulr_ge0 (ler0n R 2) (ltW cp)) (exprn_ge0 i (ler0n R 2)).
by rewrite lerBlDr lerDl.
Qed.
End GaussianGrowth.
Section GaussianCoefficient.
Variables (R : realType) (m : nat).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).

(** Source for [aer_gaussian_growth]: blueprint eq:lt:polynomial-dilation.
    The coefficient depends only on the dimension and the
    exponent in the growth bound. *)
Theorem aer_gaussian_growth (J : R) :
  0 < J -> exists K : R, 0 < K /\
    forall (X : metricType R) (mu : set X -> \bar R) (x : X) (s A T : R),
    is_measure mu -> (forall Z0, borel_set Z0 -> measure_measurable mu Z0) ->
    0 < s -> 0 <= A -> 1 <= T ->
    (forall t, 1 <= t <= T -> (mu (metric_open_ball x (t*s)%R) <= (A * pow t J * s^+m)%:E)%E) ->
    (measure_with_density mu (real_total_integrand (aer_gaussian x s m))
      (metric_open_ball x (T*s)%R) <= (K*A)%:E)%E.
Proof.
move=> jp.
have [C [cp decay]] := aer_gaussian_decay (ltW jp).
exists (Z*(1+2*C)); split.
- apply: (mulr_gt0 (aer_gaussian_factor_positive R m)).
  by rewrite ltr_wpDr // mulr_ge0 ?ler0n // ltW.
move=> X mu x s A T mm bm sp an t1 growth.
exact (aer_gaussian_sum_bound sp mm bm an jp t1 growth decay cp).
Qed.
End GaussianCoefficient.
