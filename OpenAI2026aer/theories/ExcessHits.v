(** OpenAI (2026), Lemma 5.1 and Lemma 6.4.
    A quantitative lower bound for the mass of hitting centres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct.
From OpenAI2026aer Require Import ContactCell ContactDomain.
From Federer Require Import CompactMetricSubset CompactMaximum
  MeasureUP MeasureBasic MeasureSplit RadonMeasureUP MeasureSupport RadonSupport
  MeasureAlmostBasic MeasureScaleIntegral MeasurePushforward
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP
  BorelRegularMeasureUP RadonBorelRegularity.
From OpenAI2026aer Require Import ContactProbability ContactBorelSource
  ContactSolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessHits.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation W := [the metricType R of Y].
Local Notation measure := (set X -> \bar R).
Local Notation prob := (@aer_contact_probability R W).
Let pi := @fst X line.
Variables D H : set Y.
Variable m : R.
Variable sigma : set Y -> \bar R.
Hypotheses (mp : 0 < m) (pr : prob sigma).
Local Notation h := (measure_scale m (measure_pushforward pi sigma)).
Local Notation mass := (measure_scale m sigma).
Local Notation centres := (pi @` (measure_support sigma `&` H)).

(** Source for [aer_excess_hits]: blueprint ex:bottom and pk:contact-charge.
    Project only the hitting part of the support. No measurability
    hypothesis on the image enters the estimate. *)
Theorem aer_excess_hits (a b : R) :
    measure_support sigma `<=` D ->
    (mass (D `\` H) <= a%:E)%E ->
    a+b <= m -> (b%:E <= h centres)%E.
Proof.
move=> inside bound large.
have [ms [rs total]] := pr.
have mm := measure_scale_is_measure ms mp.
have sub : setT `<=` ((D `\` H) `|` (pi @^-1` centres)) `|` (~` measure_support sigma).
  move=> z _; case: (pselect (measure_support sigma z))=> hz; last by right.
  left; case: (pselect (H z))=> hit; last by left; split; [exact (inside _ hz)|].
  by right; exists z.
have le := @measure_binary_cover R W mass mm _ _ _ sub.
have null : mass (~` measure_support sigma) = 0%E.
  by rewrite /measure_scale (radon_support_complement_null ms rs) mule0.
have full : mass setT = m%:E by rewrite /measure_scale total mule1.
rewrite full null adde0 in le.
have pair := @measure_binary_cover R W mass mm _ _ _ (@subset_refl _
  ((D `\` H) `|` (pi @^-1` centres))).
have high : (m%:E <= a%:E + h centres)%E.
  exact (le_trans le (le_trans pair (leeD bound (lexx _)))).
have cost : ((a+b)%:E <= a%:E + h centres)%E := le_trans
  (ltac:(by rewrite lee_fin) : ((a+b)%:E <= m%:E)%E) high.
by rewrite EFinD leeD2lE in cost.
Qed.
End ExcessHits.
