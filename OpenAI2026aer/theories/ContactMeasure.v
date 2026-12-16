(** OpenAI (2026), Lemma 4.1. A contact measure for
    every finite signed Borel source of positive mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval finmap cardinality normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureUP RadonMeasureUP MeasureSupport
  RealSegmentIntegralDifference SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactMaximum ContactDomain ContactCarrier
  ContactPenalty ContactSigns ContactProbability ContactSource.
From Federer Require Import MeasureIntegralUP MeasurePushforward
  MeasureScaleIntegral PartialFunctionUP PartialZeroExtension
  MeasureIntegralGraphEquivalence TopologicalBorel BorelFunctionUP.
From OpenAI2026aer Require Import ContactCell ContactBorel ContactComparison
  ContactBorelSource ContactProjection.
From Federer Require Import AffineGroupTopology EuclideanAdditiveGroup
  BorelRegularMeasureUP RadonBorelRegularity StieltjesDistributionFunction.
From OpenAI2026aer Require Import ContactTransfer ContactAmbient.
From OpenAI2026aer Require Import ContactSolution ContactGaussian
  ContactHeatKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Measure.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Variable d : R.
Local Notation G := (@aer_contact_gaussian R n d).
Local Notation F := (@aer_contact_average R n G).
Local Notation excess := (@aer_contact_excess R n G).
Hypothesis dp : 0 < d.

(** Source for [aer_contact_gaussian_integral]: blueprint ct:new-smoothing.
    The ambient convolution is an actual finite integral at
    every positive scale. *)
Theorem aer_contact_gaussian_integral (mu : measure) x s :
    @aer_contact_finite_measure R V mu -> 0 < s ->
    is_measure_integral mu (real_total_integrand (fun y => G (x-y,s)))
      (F mu (x,s))%:E.
Proof.
move=> fm sp.
have [k [p [q [heat [per [_ eq]]]]]] := @aer_contact_periodised_heat R n s d sp dp.
have ck := @aer_contact_heat_continuous R n s k p q heat.
pose E := @aer_contact_cube R n d.
have ce := @aer_contact_cube_compact R n d.
have [r [br rep]] := @aer_contact_borel_cover R n d E ce
  (@aer_contact_cover_cube R n d dp).
have h := @aer_contact_average_integral R n E d k ck per r br rep ce mu x s fm.
have same : (fun y : X => G (x-y,s)) = (fun y : X => k (x-y,s)).
  by apply: funext=> y; rewrite /G (eq _ s (lexx _)).
change (is_measure_integral mu (real_total_integrand (fun y => G (x-y,s)))
  (@radon_value R V mu (fun y => G (x-y,s)))%:E).
rewrite same; exact h.
Qed.

(** Source for [aer_contact_average_nonnegative]: blueprint
    ct:new-smoothing. In particular this applies to the
    projected Radon measure h at every positive scale. *)
Theorem aer_contact_average_nonnegative (mu : measure) x s :
    is_measure mu -> is_radon_measure mu -> (mu setT < +oo)%E ->
    0 < s -> 0 <= F mu (x,s).
Proof.
move=> hm hr small sp.
have fm : @aer_contact_finite_measure R V mu.
  constructor; first exact hm.
  - exact (@borel_regular_borel_measurable R V mu hm (radon_borel_regular hm hr)).
  - exact small.
have h0 := @constant_integral R X mu hm small 0.
rewrite mul0r in h0.
have h := @aer_contact_gaussian_integral mu x s fm sp.
apply: (@real_total_integral_le R X mu hm _ _ _ _ h0 h)=> y.
exact (ltW (@aer_contact_gaussian_positive R n d (x-y) s dp sp)).
Qed.

Variables a c : R.
Variable D : set Y.
Variable E : set X.
Variables mu nu : measure.
Let m := @aer_contact_signed_mass R V mu nu.

(** Source for [aer_lemma_4_1]: OpenAI (2026), Lemma 4.1
    and blueprint ct:contact. The two positive measures
    represent the signed source by their difference. The
    compact set E may contain several representatives of
    the same point of the torus. *)
Theorem aer_lemma_4_1 :
    @aer_contact_domain R V a c D ->
    @aer_contact_periodic_domain R n d D ->
    compact E -> @aer_contact_cover R n d E ->
    @aer_contact_finite_measure R V mu ->
    @aer_contact_finite_measure R V nu -> 0 < m ->
    @aer_contact_result R n D E m (excess mu nu).
Proof.
move=> dom pd ce cover fm fn mp.
have ap := aer_contact_bottom_pos dom.
have [k [p [q [heat [per [flat eq]]]]]] :=
  @aer_contact_periodised_heat R n a d ap dp.
apply: (@aer_contact_solution R n D E d a c dom pd ce cover mu nu
  fm fn mp G k p q heat per flat).
by move=> x s lo; rewrite /G (eq x s lo).
Qed.
End Measure.
