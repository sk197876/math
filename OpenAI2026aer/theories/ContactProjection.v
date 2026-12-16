(** OpenAI (2026), Lemma 4.1. The positive spatial measure
    associated with a probability on the entrance boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  MeasurePushforward ProperMapUP RadonProperPushforward MeasureScaleIntegral
  RadonWeightedPushforwardIntegral MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Projection.
Variable R : realType.
Variables X Y : metricType R.
Local Notation line := (real_line_metric R).
Local Notation prob := (@aer_contact_probability R X).
Hypothesis cx : compact (@setT X).
Hypothesis ly : locally_compact (@setT Y).
Variable p : X -> Y.
Hypothesis cp : continuous p.
Variable m : R.
Hypothesis mp : 0 < m.

(** Source for [aer_contact_image_measure]: blueprint ct:new-projection.
    The measure is m times the image by p. *)
Definition aer_contact_image_measure (mu : set X -> \bar R) :=
  measure_scale m (measure_pushforward p mu).

Local Notation H := aer_contact_image_measure.

(** Source for [aer_contact_projection]: blueprint ct:new-projection.
    A continuous map on a compact domain is proper. Its scaled
    image is a positive Radon measure of mass m. *)
Lemma aer_contact_projection mu :
    prob mu -> is_measure (H mu) /\ is_radon_measure (H mu) /\
      H mu setT = m%:E.
Proof.
move=> [hm [hr mass]].
have proper : is_proper_map p.
  move=> K ck; apply: subclosed_compact cx (subsetT _).
  apply: preimage_closed; last exact: compact_closed (@metric_hausdorff R Y) ck.
  by move=> x _; exact: cp.
have im := @measure_pushforward_is_measure R X Y p mu hm.
have rad := @proper_continuous_radon_pushforward R X Y mu hm hr p
  (@metric_hausdorff R Y) ly cp proper.
split; first exact: measure_scale_is_measure im mp.
split; first exact: measure_scale_radon im rad mp.
by rewrite /H /measure_scale /measure_pushforward preimage_setT mass mule1.
Qed.

(** Source for [aer_contact_projection_test]: blueprint ct:new-projection.
    Continuous tests need only be bounded on the image of the
    compact source. They need no support restriction in Y. *)
Theorem aer_contact_projection_test mu (f : Y -> line) :
    prob mu -> continuous f ->
    is_measure_integral (H mu) (real_total_integrand f)
      (m * radon_value mu (fun x => f (p x)))%:E.
Proof.
move=> [hm [hr _]] cf.
have cont : continuous (fun x : X => f (p x)).
  move=> x; exact (@continuous_comp X Y line p f x (@cp x) (cf (p x))).
have val := radon_value_integral hm hr (aer_contact_test cx cont).
have pull := (@real_total_pushforward_integral_iff R X Y mu hm p f val.1 _).1 val.
have im := @measure_pushforward_is_measure R X Y p mu hm.
rewrite /H EFinM.
exact: (@measure_scale_integral R Y _ im m mp _ _ pull).
Qed.
End Projection.
