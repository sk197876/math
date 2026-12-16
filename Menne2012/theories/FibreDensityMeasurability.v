(** Menne (2012), proof of Lemma 5.7(1), p. 30.
    Instantiate the measurable fibre sums with the natural strata
    of the actual common density of the weight measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MetricDensities MeasureDerivationContext
  CompleteMetricUP PartialFunctionUP TopologicalBorel BorelFamilyBasic.
From Menne2012 Require Import NaturalDensityStrata UniversalMeasurability
  GoodFibreMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FibreDensityMeasurability.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (m : nat).
Local Notation stratum k :=
  [set x | partial_function_graph (metric_density m mu) x (k%:R : R)%:E].
Definition menne_natural_density_locus : set X := \bigcup_k stratum k.

Definition menne_natural_density_value (x : X) : nat :=
  if pselect (exists k, stratum k x) is left hx then proj1_sig (cid hx) else 0%N.

Lemma menne_natural_density_valueE (x : X) k :
  stratum k x -> menne_natural_density_value x = k.
Proof.
move=> hx; rewrite /menne_natural_density_value.
case: pselect=> [hex|outside]; last by exfalso; apply: outside; exists k.
have eq := partial_function_single_valued (proj2_sig (cid hex)) hx.
by case: eq=> /eqP; rewrite eqr_nat=> /eqP.
Qed.

Lemma menne_natural_density_layers j :
  [set x | (j < menne_natural_density_value x)%N] =
  \bigcup_(k in [set k | (j < k)%N]) stratum k.
Proof.
apply/seteqP; split=> x /=.
- move=> above.
  case: (pselect (exists k, stratum k x))=> [[k hx]|outside].
  + exists k=> //; by move: above; rewrite (menne_natural_density_valueE hx).
  + have zero : menne_natural_density_value x = 0%N.
      rewrite /menne_natural_density_value.
      case: pselect=> // hex; by contradiction.
    by move: above; rewrite zero ltn0.
- by move=> [k above hx]; rewrite (menne_natural_density_valueE hx).
Qed.

Theorem menne_good_fibre_density_measurable (Y : topologicalType)
    (p : X -> Y) (A : set X) (base_ball : set Y) (Q : nat) :
  is_derivation_measure mu ->
  is_complete_metric_space X ->
  (exists D : set X, countable D /\ dense D) ->
  hausdorff_space Y -> continuous p -> borel_set A -> borel_set base_ball ->
  menne_universally_measurable R
    (@menne_full_fibre_set R X Y p A menne_natural_density_locus
      menne_natural_density_value base_ball Q) /\
  menne_universally_measurable R
    (@menne_short_fibre_set R X Y p A menne_natural_density_locus
      menne_natural_density_value base_ball Q).
Proof.
move=> hmu complete_X sep_X hausdorff_Y hp borel_A borel_ball.
apply: (@menne_good_fibre_sets_measurable R X Y p A _ _ base_ball Q
  complete_X sep_X hausdorff_Y hp borel_A _ borel_ball).
- apply: borel_set_countable_union (countableP _) _=> k _.
  exact: (@menne_natural_density_stratum_borel R X mu m hmu k).
- move=> j; rewrite menne_natural_density_layers.
  apply: (borel_family_binary_intersection (borel_sets_family X))=> //.
  apply: borel_set_countable_union (countableP _) _=> k _.
  exact: (@menne_natural_density_stratum_borel R X mu m hmu k).
Qed.

End FibreDensityMeasurability.
