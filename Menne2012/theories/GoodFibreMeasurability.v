(** Menne (2012), Lemma 5.7(1), p. 28, for the measurability
    of X_1 and X_2. First exclude the image of the points of A
    where the density fails the natural-number condition. On the
    remaining fibres the density sum is the natural-weight sum
    of 5.5. The nullity assertion requires the geometric part of
    Lemma 3.14. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import CompleteMetricUP MappingMultiplicity
  TopologicalBorel BorelFamilyUP BorelFamilyBasic ExtendedRealOrderTopology
  CountableOrderIntervals.
From Menne2012 Require Import UniversalMeasurability NaturalFibreMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FibreSets.
Variables (R : realType) (X : choiceType) (Y : Type).
Variables (p : X -> Y) (A natural_density : set X) (density : X -> nat).
Variables (base_ball : set Y) (Q : nat).

Definition menne_fibre_all_natural : set Y :=
  [set x | forall z, mapping_fibre p A x z -> natural_density z].

Definition menne_full_fibre_set : set Y :=
  [set x | base_ball x /\ menne_fibre_all_natural x /\
    @menne_natural_fibre_sum R X Y p A density x = Q%:R%:E].

Definition menne_short_fibre_set : set Y :=
  [set x | base_ball x /\ menne_fibre_all_natural x /\
    @menne_natural_fibre_sum R X Y p A density x <= Q.-1%:R%:E].

Lemma menne_fibre_all_naturalE :
  menne_fibre_all_natural = ~` (p @` (A `\` natural_density)).
Proof.
apply/seteqP; split=> x.
- move=> natural_z [z [zA not_natural] hz]; apply: not_natural.
  by apply: natural_z; split.
- move=> outside z [zA pz]; apply: contrapT=> not_natural.
  apply: outside; exists z=> //; by split.
Qed.
End FibreSets.

Theorem menne_good_fibre_sets_measurable (R : realType) (X : metricType R)
    (Y : topologicalType) (p : X -> Y) (A natural_density : set X)
    (density : X -> nat) (base_ball : set Y) (Q : nat) :
  is_complete_metric_space X ->
  (exists D : set X, countable D /\ dense D) ->
  hausdorff_space Y -> continuous p ->
  borel_set A -> borel_set natural_density -> borel_set base_ball ->
  (forall j, borel_set (A `&` [set z | (j < density z)%N])) ->
  menne_universally_measurable R
    (@menne_full_fibre_set R X Y p A natural_density density base_ball Q) /\
  menne_universally_measurable R
    (@menne_short_fibre_set R X Y p A natural_density density base_ball Q).
Proof.
move=> complete_X sep_X hausdorff_Y hp borel_A borel_natural borel_base layers.
have hB := @menne_universally_measurable_family R Y.
have valid : menne_universally_measurable R (@menne_fibre_all_natural X Y p A natural_density).
  rewrite menne_fibre_all_naturalE -setTD; apply: (borel_family_complement hB).
  exact: (@menne_5_2_4 R X Y p _ complete_X sep_X hausdorff_Y hp
    (borel_set_difference borel_A borel_natural)).
have mb := @menne_5_2_1 R Y _ borel_base.
have hdensity := @menne_5_5_natural R X Y p A density
  complete_X sep_X hausdorff_Y hp layers.
pose S := @menne_natural_fibre_sum R X Y p A density.
have exact_Q : menne_universally_measurable R
    (S @^-1` [set (Q%:R : R)%:E]).
  apply: (menne_5_2_2 hdensity); apply: closed_borel_set.
  exact/accessible_closed_set1/hausdorff_accessible/order_hausdorff.
have at_most_Q : menne_universally_measurable R
    (S @^-1` [set u : extended_real_line R | u <= Q.-1%:R%:E]).
  apply: (menne_5_2_2 hdensity); apply: closed_borel_set.
  have e : [set u : extended_real_line R | u <= Q.-1%:R%:E]
      = ~` [set u : extended_real_line R | Q.-1%:R%:E < u].
    by apply/seteqP; split=> u; rewrite /= leNgt; move/negP.
  rewrite e; apply: open_closedC.
  exact: (@order_strict_upper_ray_open _
    [the orderTopologicalType _ of order_topology (\bar R)] _).
split.
- exact: (borel_family_binary_intersection hB mb
    (borel_family_binary_intersection hB valid exact_Q)).
- exact: (borel_family_binary_intersection hB mb
    (borel_family_binary_intersection hB valid at_most_Q)).
Qed.
