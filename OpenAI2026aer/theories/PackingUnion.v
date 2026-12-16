(** OpenAI (2026), Lemma 6.3. Comparison on the union of the stopping cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingUnion.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.

(** Source for [aer_packing_charge]: blueprint pk:new-paying
    and pk:new-retrace. The pieces on the left need
    only cover S. The first cubes on the right are disjoint. *)
Lemma aer_packing_charge (mu nu : measure) (c : R) (A : set J) (S : set X) (F : J -> set X) :
    is_measure mu -> is_measure nu -> (0 < c)%R ->
    (forall i, A i -> measure_measurable nu (Q i)) ->
    S `<=` \bigcup_(i in fstQ A) F i ->
    (forall i, fstQ A i -> mu (F i) <= c%:E * nu (Q i)) ->
    mu S <= c%:E * nu (region A).
Proof.
move=> mm mn cp mq cover local0.
have count : countable (fstQ A) by exact: countableP.
have scaled := measure_scale_is_measure mn cp.
have meas i (fi : fstQ A i) := @measure_scale_measurable R X nu mn c (Q i) (mq _ fi.1).
have disj := @aer_packing_first_disjoint X J Q depth forest A.
have value := @measure_countable_disjoint_additivity R X J (measure_scale c nu) scaled
  (fstQ A) Q count meas disj.
rewrite (@aer_packing_first_cover X J Q depth A) /measure_scale in value.
apply: le_trans (@measure_indexed_cover R X J mu mm S (fstQ A) F count cover) _.
by rewrite value; apply: nonnegative_sum_mono=> i fi; exact (local0 _ fi).
Qed.

(** Source for [aer_packing_union]: blueprint pk:new-retrace.
    Apply the same comparison to all the cubes in a family. *)
Lemma aer_packing_union (mu nu : measure) (c : R) (A : set J) :
    is_measure mu -> is_measure nu -> (0 < c)%R ->
    (forall i, A i -> measure_measurable nu (Q i)) ->
    (forall i, A i -> mu (Q i) <= c%:E * nu (Q i)) ->
    mu (region A) <= c%:E * nu (region A).
Proof.
move=> mm mn cp mq local0.
apply: (@aer_packing_charge mu nu c A (region A) Q mm mn cp mq).
- by rewrite (@aer_packing_first_cover X J Q depth A); move=> x hx.
by move=> i fi; exact (local0 _ fi.1).
Qed.
End PackingUnion.
