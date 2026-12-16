(** OpenAI (2026), Corollary 2.8. The integral of the Gaussian
    over one annulus under a polynomial growth bound. *)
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

From OpenAI2026aer Require Import WeightedBounds GaussianKernel GaussianDecay.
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

Section GaussianAnnulus.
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

(** Source for [aer_gaussian_factor_positive]: blueprint
    lt:weightedballs, definition of the Gaussian. *)
Lemma aer_gaussian_factor_positive : 0 < Z.
Proof.
have pos := real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
exact (real_power_strictly_positive _ (mulr_gt0 (ltr0n R 2) pos)).
Qed.

(** Source for [aer_gaussian_annulus]: blueprint eq:lt:polynomial-dilation.
    Use the value at the inner radius for the Gaussian and
    the mass of the outer ball for the measure. *)
Lemma aer_gaussian_annulus (t w D : R) (A : set X) :
  0 <= t -> borel_set A -> A `<=` B w ->
  (forall z, A z -> t*s <= mdist x z) ->
  (mu (B w) <= (D*s^+m)%:E)%E ->
  (wt A <= (Z * (E (-(t^+2/2)) * D))%:E)%E.
Proof.
move=> tn ba sub low high.
have rp := exprn_gt0 m sp.
have ip : 0 < (s^+m)^-1 by rewrite invr_gt0.
have pos := mulr_gt0 aer_gaussian_factor_positive ip.
have cp := mulr_gt0 pos (real_exponential_positive laws (-(t^+2/2))).
have cap y (ay : A y) : G y <= Z*(s^+m)^-1 * E (-(t^+2/2)).
  have le : t <= mdist x y / s by rewrite ler_pdivlMr //; exact (low y ay).
  rewrite /aer_gaussian (ler_pM2l pos) real_exponential_order lerN2.
  exact (ler_wpM2r (ltac:(by rewrite invr_ge0) : 0 <= (2:R)^-1)
    (lerXn2r 2 tn (le_trans tn le) le)).
apply: (le_trans (aer_weighted_upper mm (@bm _ ba) cp cap)).
have nn : (0 <= (Z*(s^+m)^-1*E (-(t^+2/2)))%:E)%E by rewrite lee_fin ltW.
apply: (le_trans (lee_wpmul2l nn (le_trans (measure_mono mm sub) high))).
rewrite -EFinM lee_fin le_eqVlt; apply/orP; left; apply/eqP.
by field; rewrite gt_eqF.
Qed.
Variables (A J T C : R).
Local Notation cut t := (Num.min t T).
Hypotheses (an : 0 <= A) (jp : 0 < J) (t1 : 1 <= T)
  (growth : forall t, 1 <= t <= T -> (mu (B t) <= (A * pow t J * s^+m)%:E)%E)
  (decay : forall t : R, 1 <= t -> E (-(t^+2/2)) * pow (2*t) J <= C/t).

(** Source for [aer_gaussian_core]: blueprint eq:lt:polynomial-dilation.
    No decay factor is needed inside the ball of radius s. *)
Lemma aer_gaussian_core : (wt (B 1) <= (Z*A)%:E)%E.
Proof.
have hx z (_ : B 1 z) : 0*s <= mdist x z by rewrite mul0r mdist_ge0.
have base := @growth 1 (ltac:(by rewrite lexx t1)).
rewrite real_power_one_base mulr1 in base.
have bound := aer_gaussian_annulus (lexx 0)
  (open_borel_set (metric_open_ball_open x (1*s))) (@subset_refl X (B 1)) hx base.
have zero : -((0:R)^+2/2) = 0 by field.
by rewrite zero (real_exponential_zero laws) (mul1r A) in bound.
Qed.

(** Source for [aer_gaussian_shell]: blueprint eq:lt:polynomial-dilation.
    Truncate the last annulus at T. The density is evaluated
    on the whole closed inner edge. *)
Theorem aer_gaussian_shell (t : R) :
  1 <= t -> (wt (B (cut (2*t)%R) `\` B t) <= (Z*A*(C/t))%:E)%E.
Proof.
move=> ht.
have tp := lt_le_trans ltr01 ht.
have le : t <= 2*t by apply: ler_peMl (ltW tp) _; rewrite ler1n.
have low : 1 <= cut (2*t) by rewrite le_min (le_trans ht le) t1.
have high : cut (2*t) <= 2*t by rewrite ge_min lexx.
have ok : 1 <= cut (2*t) <= T by rewrite low ge_min lexx orbT.
have big := real_power_monotone (le_trans ler01 low) high jp.
have bound : (mu (B (cut (2*t)%R)) <= (A*pow (2*t) J * s^+m)%:E)%E.
  apply: (le_trans (@growth _ ok)); rewrite lee_fin.
  exact (ler_wpM2r (ltW (exprn_gt0 m sp)) (ler_wpM2l an big)).
have ba := borel_family_difference (borel_sets_family X)
  (open_borel_set (metric_open_ball_open x (cut (2*t)*s)))
  (open_borel_set (metric_open_ball_open x (t*s))).
have sub : B (cut (2*t)) `\` B t `<=` B (cut (2*t)) by move=> y [hy _].
have more y (hy : (B (cut (2*t)) `\` B t) y) : t*s <= mdist x y.
  by rewrite leNgt; apply/negP; exact hy.2.
apply: (le_trans (aer_gaussian_annulus (ltW tp) ba sub more bound)).
rewrite lee_fin.
have cmp := ler_wpM2l (mulr_ge0 (ltW aer_gaussian_factor_positive) an) (@decay t ht).
apply: (le_trans _ cmp).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End GaussianAnnulus.
