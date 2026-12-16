(** OpenAI (2026), Lemma 4.1 in the notation of the
    blueprint. The signed measure is the one determined by
    a Daniell integral on the continuous functions of compact
    support. *)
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
From Federer Require Import AffineGroupTopology EuclideanAdditiveGroup.
From OpenAI2026aer Require Import ContactTransfer ContactAmbient.
From OpenAI2026aer Require Import ContactSolution ContactGaussian
  ContactHeatKernel.
From Federer Require Import CompactSupportFunctionUP DaniellIntegralUP.
From OpenAI2026aer Require Import ContactDaniell ContactMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section DaniellContact.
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
Variables a c : R.
Variable D : set Y.
Variable E : set X.
Variable A : (X -> R) -> R.
Hypothesis da :
  is_daniell_integral (@compactly_supported_continuous_functions R X) A.
Local Notation mu := (@aer_contact_positive_part R n A da).
Local Notation nu := (@aer_contact_negative_part R n A da).
Local Notation variation := (@aer_contact_variation R n A da).
Local Notation value := (@aer_contact_daniell_value R n A da).
Local Notation m := (value (fun _ => 1)).

(** Source for [aer_contact_daniell_average]: blueprint ct:new-smoothing-def.
    Integration of the periodised Gaussian against the
    signed source. *)
Definition aer_contact_daniell_average (y : X * line) :=
  value (fun z => G (y.1-z,y.2)).
Local Notation S := aer_contact_daniell_average.
Hypothesis finite : (variation setT < +oo)%E.

(** Source for [aer_contact_daniell_integrals]: blueprint ct:new-smoothing.
    These values are differences of two actual finite
    integrals on the full Euclidean space. *)
Theorem aer_contact_daniell_integrals x s : 0 < s ->
    exists u v : R,
      is_measure_integral mu (real_total_integrand (fun z => G (x-z,s))) u%:E /\
      is_measure_integral nu (real_total_integrand (fun z => G (x-z,s))) v%:E /\
      S (x,s) = u-v.
Proof.
move=> sp.
have [fm fn] := @aer_contact_parts_finite R n A da finite.
exists (F mu (x,s)), (F nu (x,s)).
split; first exact (@aer_contact_gaussian_integral R n d dp mu x s fm sp).
split; last by [].
exact (@aer_contact_gaussian_integral R n d dp nu x s fn sp).
Qed.

(** Source for [aer_lemma_4_1_daniell]: blueprint ct:contact,
    corresponding to OpenAI (2026), Lemma 4.1. *)
Theorem aer_lemma_4_1_daniell :
    @aer_contact_domain R V a c D ->
    @aer_contact_periodic_domain R n d D ->
    compact E -> @aer_contact_cover R n d E -> 0 < m ->
    @aer_contact_result R n D E m (fun h y => S y - F h y).
Proof.
move=> dom pd ce cover mp.
have [fm fn] := @aer_contact_parts_finite R n A da finite.
have eq := @aer_contact_daniell_mass R n A da finite.
rewrite eq in mp *.
exact (@aer_lemma_4_1 R n d dp a c D E mu nu dom pd ce cover fm fn mp).
Qed.
End DaniellContact.
