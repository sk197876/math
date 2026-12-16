(** Menne (2010), Lemma 3.7, p. 383. The supremum of the
    normalised masses of stationary integral varifolds with
    one tangent direction is attained and is strictly below M. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricSubsetBackground RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardCompactnessTheorem.
From Menne2010 Require Import StationaryLayerLocalCompactness StationaryLayerRatioContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerMaximum.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation U := (@metric_open_ball R X (0:X) 1).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation S := [the choiceType of (allard_weak_space R L * real_line_metric R)%type].
Variable T : projection_grassmann R m k.+1.
Local Notation family M := (@menne_3_7_stationary_local_family R k l T M).
Local Notation admissible M l1 l2 := [set x : S | family M x.1 /\ l1 <= x.2 <= l2].
Local Notation ratio := (@menne_3_7_local_ratio R k l).

Theorem menne_3_7 M l1 l2 :
  0 < M -> (forall j : nat, M <> j%:R) -> 0 < l1 -> l1 < l2 -> l2 < 1 ->
  exists V : allard_weak_space R L, exists r : R,
    family M V /\ l1 <= r <= l2 /\
    ratio V r = sup ((fun x : S => ratio x.1 x.2) @` admissible M l1 l2) /\ ratio V r < M.
Proof.
exact: (@menne_3_7_stationary_layer_maximum R k l T M l1 l2
  (@allard_6_4 R m k (leq_addr l k.+1))).
Qed.

Corollary menne_3_7_uniform_gap M l1 l2 :
  0 < M -> (forall j : nat, M <> j%:R) -> 0 < l1 -> l1 < l2 -> l2 < 1 ->
  exists N : R, N < M /\ forall V r, family M V -> l1 <= r <= l2 -> ratio V r <= N.
Proof.
exact: (@menne_3_7_stationary_layer_uniform_gap R k l T M l1 l2
  (@allard_6_4 R m k (leq_addr l k.+1))).
Qed.

End StationaryLayerMaximum.
