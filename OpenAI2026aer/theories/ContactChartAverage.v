(** OpenAI (2026), proof of Proposition 4.3.
    Evaluate the Gaussian tests in the original coordinates. *)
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
  ContactMassOrder ContactCombination.
From Federer Require Import DaniellIntegralUP MeasureBinaryAddition.

From OpenAI2026aer Require Import ContactGaussian ContactHeatKernel ContactMeasure
  ContactTransfer
  ContactNodeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ChartAverage.
Variables (R : realType) (n : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).
Variables N H P Q F : measure.
Variables q C c : R.
Local Notation S0 := (@aer_contact_combination R Z
  (place N) (place H) (place P) (place Q) (place F) q C c).

Local Notation G := (@aer_contact_gaussian R n l).
Local Notation avg := (@aer_contact_average R n G).
Local Notation cut := (fun mu : measure => measure_restrict mu D).
Hypotheses (rp : 0 < r) (ap : 0 < a).
Let lp : 0 < l := mulr_gt0 (ltr0n R 16) rp.
Let cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
Let cj := @metric_subset_inclusion_continuous R V S.
Variable y : X.
Variable s : R.
Hypothesis sp : 0 < s.
Let cont := @aer_contact_gaussian_continuous R n l s lp sp.

(** Source for [aer_contact_chart_average]: blueprint eq:ct:stopping-q.
    The image measure has precisely the average of the
    restriction, with the translated centre and chart factor. *)
Lemma aer_contact_chart_average (mu : measure) :
    is_measure mu -> is_radon_measure mu ->
    avg (measure_pushforward j (place mu)) (y+d,s) = a*avg (cut mu) (y,s).
Proof.
move=> mm rm.
have [mp [pr _]] := @aer_contact_placed_laws R n x r a rp ap mu mm rm.
rewrite (@aer_contact_node_average R n Z j _ cz cj mp pr l lp (y+d) s sp).
exact (@aer_contact_placed_at R n x r a rp ap mu mm rm y (fun z => G (z,s)) cont).2.
Qed.

(** Source for [aer_contact_chart_signed_average]: blueprint eq:ct:stopping-q
    and eq:ct:nearhit-scalar. The signed average in the
    localisation estimates is evaluated term by term. *)
Theorem aer_contact_chart_signed_average :
    is_measure N -> is_radon_measure N -> is_measure H -> is_radon_measure H ->
    is_measure P -> is_radon_measure P -> is_measure Q -> is_radon_measure Q ->
    is_measure F -> is_radon_measure F ->
    S0 (fun z => G (y+d-j z,s)) =
    a * (2*(avg (cut N) (y,s) - q * avg (cut H) (y,s)) -
      avg (cut P) (y,s) - C*avg (cut Q) (y,s) + c*avg (cut F) (y,s)).
Proof.
move=> mn rn mh rh mp pr mq rq mf rf.
have test mu mm rm := (@aer_contact_placed_at R n x r a rp ap
  mu mm rm y (fun z => G (z,s)) cont).2.
rewrite /S0 /aer_contact_combination (test N mn rn) (test H mh rh)
  (test P mp pr) (test Q mq rq) (test F mf rf).
rewrite /avg /aer_contact_average /=; ring.
Qed.
End ChartAverage.
