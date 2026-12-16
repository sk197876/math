(** Menne (2012), Definition 5.1 and Remark 5.2, pp. 26–27.
    The universal quantifier ranges over all measures making closed
    sets measurable. Image measurability is Federer's 2.2.13. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasurableBorelFamily MeasurePushforward MeasureRestriction
  BorelFamilyUP BorelFamilyBasic TopologicalBorel BorelFunctionUP BorelFunctionBasic
  CompleteMetricUP BorelImageMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Definition menne_universally_measurable (R : realType)
    (X : topologicalType) (A : set X) : Prop :=
  forall (mu : set X -> \bar R), is_measure mu ->
  (forall C, closed C -> measure_measurable mu C) ->
  measure_measurable mu A.

Definition menne_universally_measurable_function (R : realType)
    (X Y : topologicalType) (f : X -> Y) : Prop :=
  forall U, open U -> menne_universally_measurable R (f @^-1` U).

Lemma menne_universally_measurable_family (R : realType)
    (X : topologicalType) :
  is_borel_family setT (@menne_universally_measurable R X).
Proof.
constructor.
- move=> mu hm hclosed; exact: (borel_family_empty (measure_measurable_borel_family hm)).
- by move=> A _ x.
- move=> A hA mu hm hclosed.
  exact: (borel_family_complement (measure_measurable_borel_family hm)
    (hA mu hm hclosed)).
- move=> G hG hCount mu hm hclosed.
  apply: (borel_family_countable_union (measure_measurable_borel_family hm))=> //.
  by move=> A /hG /(_ mu hm hclosed).
- move=> G hG hCount hNE mu hm hclosed.
  apply: (borel_family_countable_intersection
    (measure_measurable_borel_family hm))=> //.
  by move=> A /hG /(_ mu hm hclosed).
Qed.

Theorem menne_5_2_1 (R : realType) (X : topologicalType) :
  @borel_set X `<=` @menne_universally_measurable R X.
Proof.
apply: (generated_borel_family_least (borel_sets_specification X)
  (@menne_universally_measurable_family R X)).
move=> U hU mu hm hclosed.
have meas := borel_family_complement (measure_measurable_borel_family hm)
  (hclosed _ (open_closedC hU)).
by rewrite setTD setCK in meas.
Qed.

Theorem menne_5_2_2 (R : realType) (X Y : topologicalType) (f : X -> Y) :
  menne_universally_measurable_function R f ->
  forall B, borel_set B -> menne_universally_measurable R (f @^-1` B).
Proof.
move=> hf.
set F := [set B | menne_universally_measurable R (f @^-1` B)].
apply: (generated_borel_family_least (borel_sets_specification Y) (_ : is_borel_family setT F)).
  have laws := @menne_universally_measurable_family R X.
  constructor.
  - rewrite /F /= preimage_set0; exact: borel_family_empty laws.
  - by move=> B _ y.
  - move=> B hB; rewrite /F /= setTD -preimage_setC.
    by have := borel_family_complement laws hB; rewrite setTD.
  - move=> G hG count_G; rewrite /F /= preimage_bigcup.
    by apply: (borel_family_indexed_union laws)=> // B /hG.
  - move=> G hG count_G nonempty_G; rewrite /F /= preimage_bigcap.
    by apply: (borel_family_indexed_intersection laws)=> // B /hG.
exact: hf.
Qed.

Theorem menne_5_2_3 (R : realType) (X Y : topologicalType) (f : X -> Y)
    (B : set Y) :
  is_borel_function f -> menne_universally_measurable R B ->
  menne_universally_measurable R (f @^-1` B).
Proof.
move=> hf hB mu hm hclosed.
apply/(measure_pushforward_restrictions_iff f mu).
move=> A; apply: hB.
- apply: measure_pushforward_is_measure.
  exact: measure_restrict_is_measure.
- move=> C hC.
  have h := @menne_5_2_1 R X _ (borel_function_preimage hf (closed_borel_set hC))
    mu hm hclosed.
  exact: ((measure_pushforward_restrictions_iff f mu C).1 h A).
Qed.

Theorem menne_5_2_4 (R : realType) (X : metricType R)
    (Y : topologicalType) (f : X -> Y) (A : set X) :
  is_complete_metric_space X ->
  (exists D : set X, countable D /\ dense D) ->
  hausdorff_space Y -> continuous f -> borel_set A ->
  menne_universally_measurable R (f @` A).
Proof.
move=> complete_X sep_X hausdorff_Y hf hA mu hm hclosed.
exact: (@continuous_borel_image_measurable R X Y f mu hm A
  complete_X sep_X hausdorff_Y hf hclosed hA).
Qed.
