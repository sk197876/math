(** OpenAI (2026), Lemma 4.2. The contact
    measure after subtracting the negative margin. *)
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
From OpenAI2026aer Require Import ContactTransfer ContactAmbient ContactSolution ContactGaussian
  ContactHeatKernel ContactRadon LocalisationMeasure LocalisationSigned.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationSource.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation V := [the metricType R of X].
Variable D : set Y.
Variable E : set X.
Variable d : R.
Local Notation v := (@aer_contact_lattice_vector R n d).
Local Notation Z := [the metricType R of (@metric_subset R V E)].
Local Notation entrance := (@aer_contact_entrance R V D E).
Local Notation K := [the metricType R of (metric_subset entrance)].
Local Notation prob := (@aer_contact_probability R K).
Let j (z : Z) := (val z : X).
Let l := @aer_contact_space R V D E.
Local Notation H := (@aer_contact_convolution R n Z j).

Local Notation measure := (set X -> \bar R).
Let pi (y : K) := (val y).1.
Local Notation W := [the metricType R of Y].
Let i (y : K) := (val y : Y).
Local Notation probability := (@aer_contact_probability R W).
Local Notation F := (@aer_contact_average R n).
Local Notation G := (@aer_contact_gaussian R n d).

Variables a c : R.
Hypothesis dp : 0 < d.
Hypothesis dom : @aer_contact_domain R V a c D.
Hypothesis pd : @aer_contact_periodic_domain R n d D.
Hypothesis ce : compact E.
Hypothesis cover : @aer_contact_cover R n d E.

Variables (A : (Z -> R) -> R) (b eta : R) (w : X -> line) (nu : measure).
Let weight (z : Z) := w (j z).
Local Notation Q := (@aer_contact_average R n G).
Local Notation m := (A weight - eta * fine (nu setT)).

(** Source for [aer_localisation_smoothed]: blueprint ct:localization,
    before eq:ct:localized-source. The factor w occurs inside the
    first integral. *)
Definition aer_localisation_smoothed (y : X * line) : line :=
  A (fun z => weight z * G (y.1-j z,y.2)) - eta * Q nu y.

(** Source for [aer_localisation_positive]: blueprint ct:contact,
    eq:ct:contact-signs and ct:localization. The mass of the
    contact measure is the integral of the weighted source less
    the prescribed fraction of the background mass. *)
Theorem aer_localisation_positive :
  @aer_contact_action R Z setT A b ->
  continuous w -> (forall x, 0 <= w x <= 1) ->
  @aer_contact_finite_measure R V nu -> 0 <= eta -> 0 < m ->
  @aer_contact_result R n D E m
    (fun h y => aer_localisation_smoothed y - Q h y).
Proof.
move=> act cw ran fn en mp.
have cj := @metric_subset_inclusion_continuous R V E.
have cwt : continuous weight.
  move=> z; exact (@continuous_comp Z X line j w z (cj z) (cw _)).
have wa := @aer_localisation_weighted R Z A b weight act cwt (fun z => ran _).
have cz := @compact_metric_subset_whole R V E ce.
have [r [br rep]] := @aer_contact_borel_cover R n d E ce cover.
have pa := @aer_contact_pull_action R V Z r cz br nu fn.
have both := @aer_contact_difference_action R Z _ _ _ _ eta wa pa en.
pose T (f : Z -> R) := A (fun z => weight z*f z) - eta * aer_contact_pull r nu f.
have mass : T (fun _ => 1) = m.
  have idw : (fun z => weight z*1) = weight by apply: funext=> z; rewrite mulr1.
  by rewrite /T idw (@aer_contact_pull_mass R V Z r nu fn).
apply: (@aer_localisation_measure R n D E d a c dp dom pd ce cover
  T _ m both mp mass aer_localisation_smoothed).
move=> x s sp.
have same : (fun y => G (x-j (r y),s)) = (fun y => G (x-y,s)).
  apply: funext=> y; have [z hz] := rep y.
  by rewrite /j hz opprB addrA addrAC (@aer_contact_gaussian_periodic R n d s dp sp).
by rewrite /T /aer_contact_pull same.
Qed.
End LocalisationSource.
