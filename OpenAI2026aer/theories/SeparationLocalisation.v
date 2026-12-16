(** OpenAI (2026), Proposition 4.3. The same Gaussian
    in the chart and on the representatives. *)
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
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationLocalisation.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation B := [the metricType R of (@metric_subset R V D)].
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation compact_measure := (set Z -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Local Notation unshift := (fun z : Z => j z - d).
Local Notation J := (fun u : X => u-d).
Local Notation G y s := (@aer_gaussian R V y s n).
Local Notation gg := (@aer_local_gaussian R n).
Local Notation closed := (@metric_closed_ball R V).
Variables (y : X) (f : X -> line).

(** Source for [aer_separation_translate_gaussian]: blueprint
    eq:ct:nearhit-scalar. The Euclidean kernel commutes
    with simultaneous translation of its arguments. *)
Lemma aer_separation_translate_gaussian (s : R) (u : X) :
  G y s u = G (y-d) s (J u).
Proof. by rewrite /aer_gaussian aer_contact_shift_distance. Qed.

(** Source for [aer_separation_translate_test]: blueprint
    eq:ct:nearhit-scalar. The same identity applies with the
    spatial cut-off in the original coordinates. *)
Lemma aer_separation_translate_test (s : R) :
  (fun z : Z => weight f (j z)*G y s (j z)) =
  (fun z : Z => gg (y-d) s f (unshift z)).
Proof. by apply: funext=> z; rewrite aer_separation_translate_gaussian. Qed.

Hypotheses (rp : 0 < r) (ap : 0 < a) (cf : continuous f)
  (off : forall u, ~ D u -> f u = 0).

(** Source for [aer_separation_translated_value]: blueprint
    eq:ct:nearhit-scalar. The volume factor applies to the
    whole test, including the cut-off. *)
Lemma aer_separation_translated_value (mu : measure) s :
  is_measure mu -> is_radon_measure mu ->
  radon_value (place mu) (fun z => weight f (j z)*G y s (j z)) =
    a*radon_value mu (gg (y-d) s f).
Proof.
move=> mm rm.
have ck := @euclidean_closed_metric_ball_compact R n x (4*r).
have pg := aer_local_gaussian_test (y-d) s ck cf off.
rewrite aer_separation_translate_test.
apply: (@aer_contact_placed_weight_test R n x r a rp ap mu mm rm _ pg.1).
by move=> u out; rewrite /aer_local_gaussian (off out) mul0r.
Qed.
End SeparationLocalisation.
