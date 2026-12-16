(** OpenAI (2026), Lemma 5.1. The projection of failed contacts. *)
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

Section ExcessFailure.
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
Local Notation centres := (pi @` (measure_support sigma `\` H)).

(** Source for [aer_excess_failed_mass]: blueprint ex:bottom.
    Only support points enter the set of occupied centres.
    The estimate holds for every set in place of D. *)
Lemma aer_excess_failed_mass : (mass (D `\` H) <= h centres)%E.
Proof.
have [ms [rs _]] := pr.
have sub : D `\` H `<=` (pi @^-1` centres) `|` (~` measure_support sigma).
  move=> y [dy out]; case: (pselect (measure_support sigma y))=> hy; last by right.
  by left; exists y.
have le := @measure_binary_cover R W sigma ms _ _ _ sub.
rewrite (radon_support_complement_null ms rs) adde0 in le.
have mn : (0 <= m%:E)%E by rewrite lee_fin (ltW mp).
exact (lee_wpmul2l mn le).
Qed.

(** Source for [aer_excess_success]: blueprint ex:bottom.
    Strict inequality in the bound for the failed contacts
    forces a hit on the support of the contact probability. *)
Theorem aer_excess_success :
    measure_support sigma `<=` D ->
    (mass (D `\` H) < m%:E)%E ->
    exists x s, measure_support sigma (x,s) /\ H (x,s).
Proof.
move=> inside bound.
have [ms [rs total]] := pr.
apply: contrapT=> out.
have sub : setT `<=` (D `\` H) `|` (~` measure_support sigma).
  move=> [x s] _; case: (pselect (measure_support sigma (x,s)))=> hy; last by right.
  by left; split; [exact (inside _ hy)|move=> hit; apply: out; exists x,s].
have le := @measure_binary_cover R W sigma ms _ _ _ sub.
rewrite total (radon_support_complement_null ms rs) adde0 in le.
have mn : (0 <= m%:E)%E by rewrite lee_fin (ltW mp).
by have := lee_wpmul2l mn le; rewrite mule1 leNgt bound.
Qed.
End ExcessFailure.
