(** OpenAI (2026), Lemma 4.1. View the probability on
    the entrance boundary as a Radon measure on the ambient
    product and identify the support of its projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype set_interval ereal lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  MeasureAlmostBasic MeasureSupport RadonSupport
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  MeasurePushforward ProperMapUP RadonProperPushforward MeasureScaleIntegral
  RadonWeightedPushforwardIntegral MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactProjection.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Ambient.
Variable R : realType.
Variables X Y : metricType R.
Local Notation line := (real_line_metric R).
Local Notation prob := (@aer_contact_probability R X).
Hypothesis cx : compact (@setT X).
Variable p : X -> Y.
Hypothesis cp : continuous p.
Variable mu : set X -> \bar R.
Hypothesis pr : prob mu.
Local Notation image := (measure_pushforward p mu).

(** Source for [aer_contact_push_support]: blueprint ct:new-projection.
    The image of the support is compact. Its complement is an
    open set of image measure zero. *)
Theorem aer_contact_push_support :
    measure_support image `<=` p @` measure_support mu.
Proof.
have [hm [hr mass]] := pr.
have cs : compact (measure_support mu).
  exact (subclosed_compact (@measure_support_closed R X mu) cx (subsetT _)).
have ci := continuous_compact (continuous_subspaceT cp) cs.
have cl := compact_closed (@metric_hausdorff R Y) ci.
move=> y hy; apply: contrapT=> out.
rewrite (@measure_support_formula R Y image) in hy.
apply: hy; exists (~` (p @` measure_support mu)); last exact out.
split; first exact (closed_openC cl).
apply: (@measure_null_subset R X mu hm (p @^-1` (~` (p @` measure_support mu)))
  (~` measure_support mu) _ (radon_support_complement_null hm hr)).
by move=> x hx sx; apply: hx; exists x.
Qed.

(** Source for [aer_contact_scaled_support]: blueprint ct:new-projection.
    Scaling the image does not enlarge its support. *)
Lemma aer_contact_scaled_support (m : R) :
    measure_support (measure_scale m image) `<=` p @` measure_support mu.
Proof.
move=> y hy; apply: aer_contact_push_support.
rewrite (@measure_support_formula R Y image).
move=> [U [ou null] uy].
rewrite (@measure_support_formula R Y (measure_scale m image)) in hy.
apply: hy; exists U; last exact uy.
split; first exact ou.
by rewrite /measure_scale null mule0.
Qed.

(** Source for [aer_contact_push_probability]: blueprint ct:contact.
    The unscaled image is a Radon probability. *)
Theorem aer_contact_push_probability :
    locally_compact (@setT Y) -> @aer_contact_probability R Y image.
Proof.
move=> ly.
have h := @aer_contact_projection R X Y cx ly p cp 1 ltr01 mu pr.
have eq : @aer_contact_image_measure R X Y p 1 mu = image.
  by apply: funext=> U; rewrite /aer_contact_image_measure /measure_scale mul1e.
by rewrite eq in h.
Qed.
End Ambient.

(** Source for [aer_contact_real_locally_compact]: blueprint ct:contact.
    Closed bounded intervals are compact neighbourhoods on
    the scale axis. *)
Lemma aer_contact_real_locally_compact (R : realType) :
    locally_compact (@setT (real_line_metric R)).
Proof.
move=> s _; rewrite withinET.
exists `[s-1,s+1].
- apply/nbhs_ballP; exists 1; first exact: ltr01.
  move=> t h; change (is_true (`|s-t| < 1)) in h.
  rewrite ltr_norml in h; have [lo hi] := andP h.
  by rewrite /= in_itv /=; apply/andP; split; lra.
- have c := @segment_compact R (s-1) (s+1).
  split; first exact c.
  exact (compact_closed (@metric_hausdorff R
    [the metricType R of (real_line_metric R)]) c).
Qed.
