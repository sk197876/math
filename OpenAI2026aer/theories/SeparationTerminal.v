(** OpenAI (2026), Proposition 4.3. The estimate at the
    last generation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement ContactPlacementTests TotalVariation MassVariation
  ContactMassOrder ContactCombination ContactComponents ContactChart
  ContactAction LocalisationSigned.
From Federer Require Import StieltjesDistributionFunction.
From Federer Require Import DaniellIntegralUP MeasureBinaryAddition.

From OpenAI2026aer Require Import ContactChartComponents ContactChartBalls
  GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation SeparationChartData NearHitRates GaussianTail GaussianDivergence ContactTerminal InwardSignedWeight.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationTerminal.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Local Notation measure := (set X -> \bar R).
Local Notation cb := (@metric_closed_ball R V).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Variables N H rho P Q F : measure.
Variables q C c a T : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation A := (@aer_contact_combination R V N H P Q F q C c).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Hypothesis tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho.

(** Source for [aer_separation_terminal]: blueprint
    eq:ct:node-conclusion. At the last generation the
    absolute value bound suffices at every radius. *)
Theorem aer_separation_terminal :
  0 <= q -> 1 <= C -> 0 <= c <= 1 -> (forall Y, (F Y <= P Y)%E) -> 0 <= a ->
  forall x r, 0 < r -> forall w, test x r w ->
    a*A w <= (C+3)*(fine ((a%:E * tau (cb x (4*r)%R))%E)+E (-T)*r^+n).
Proof.
move=> qp c1 small far an x r rp w wt.
have [[cw _] _] := @aer_inward_signed_compact R n x r rp w wt.
have off y (out : ~ cb x (4*r) y) : w y = 0.
  apply: (aer_inward_signed_zero wt).
  rewrite leNgt; apply/negP=> h; apply: out.
  apply: (le_trans (ltW h)); apply: ler_peMl (ltW rp) _.
  by rewrite ler1n.
have bound := @aer_contact_terminal R V N H rho P Q F q C c mn rn mh rh
  mp pr mq rq mf rf qp c1 small tv far (cb x (4*r)) w a
  (@euclidean_closed_metric_ball_compact R n x (4*r)) cw an
  (aer_inward_signed_range wt) off.
apply: (le_trans (ler_norm _) (le_trans bound _)).
have cn : 0 <= C+3 by lra.
apply: (ler_wpM2l cn); rewrite lerDl.
exact (mulr_ge0 (ltW (real_exponential_positive (@RealExponential.laws R) _))
  (exprn_ge0 _ (ltW rp))).
Qed.
End SeparationTerminal.
