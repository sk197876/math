(** Menne (2012), Lemma 5.7(6), p. 28. The local bad set is Borel.
    Its base image and the two defect sets are universally
    measurable by 5.2. The Borel cylinder, base ball and the two
    measurability conclusions of 5.7(1)–(2) are the inputs here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology.
From Federer Require Import CompleteMetricUP BorelFamilyUP BorelFamilyBasic
  TopologicalBorel BorelFunctionBasic.
From Menne2012 Require Import UniversalMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section BadFibreRegions.
Variables (X Y : Type) (p : X -> Y).
Variables (B cylinder : set X) (base_ball X1 : set Y).

Definition menne_local_bad_set : set X := cylinder `&` B.

Definition menne_base_defect_set : set Y :=
  base_ball `\` (X1 `\` (p @` menne_local_bad_set)).

Definition menne_cylinder_defect_set : set X :=
  cylinder `&` (p @^-1` menne_base_defect_set).

End BadFibreRegions.

Local Lemma universally_measurable_difference (R : realType)
    (X : topologicalType) (A B : set X) :
  menne_universally_measurable R A -> menne_universally_measurable R B ->
  menne_universally_measurable R (A `\` B).
Proof.
exact: (borel_family_difference (@menne_universally_measurable_family R X)).
Qed.

Theorem menne_5_7_6 (R : realType) (X : metricType R)
    (Y : topologicalType) (p : X -> Y)
    (B cylinder : set X) (base_ball X1 : set Y) :
  is_complete_metric_space X ->
  (exists D : set X, countable D /\ dense D) ->
  hausdorff_space Y -> continuous p ->
  borel_set B -> borel_set cylinder -> borel_set base_ball ->
  menne_universally_measurable R X1 ->
  borel_set (menne_local_bad_set B cylinder) /\
  menne_universally_measurable R (menne_base_defect_set p B cylinder base_ball X1) /\
  menne_universally_measurable R (menne_cylinder_defect_set p B cylinder base_ball X1).
Proof.
move=> complete_X sep_X hausdorff_Y hp borel_B borel_cylinder borel_base meas_X1.
have borel_local : borel_set (menne_local_bad_set B cylinder).
  apply: (borel_family_binary_intersection (borel_sets_family X));
    [exact: borel_cylinder | exact: borel_B].
have meas_image : menne_universally_measurable R (p @` menne_local_bad_set B cylinder).
  exact: menne_5_2_4 complete_X sep_X hausdorff_Y hp borel_local.
have meas_base : menne_universally_measurable R
    (menne_base_defect_set p B cylinder base_ball X1).
  apply: universally_measurable_difference; first exact: menne_5_2_1 borel_base.
  exact: universally_measurable_difference meas_X1 meas_image.
split; first exact: borel_local.
split; first exact: meas_base.
apply: (borel_family_binary_intersection (@menne_universally_measurable_family R X)).
- exact: menne_5_2_1 borel_cylinder.
- exact: menne_5_2_3 (continuous_borel_function hp) meas_base.
Qed.
