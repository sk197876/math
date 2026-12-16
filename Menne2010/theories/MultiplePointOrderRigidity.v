(** Menne (2010), 2.1, pp. 373–374. Atoms of a positive
    multiple point carry nonnegative multiplicities of fixed
    total mass. A pointwise comparison of two such sets of
    multiplicities forces equality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit WeightedCountingMeasure NonnegativeSum.
From Menne2010 Require Import MultiplePoints MultiplePointMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplePointOrderRigidity.
Variables (R : realType) (V : choiceType) (Q : nat).
Local Notation mass A := (@menne_multiple_point_mass R V Q A).

Theorem menne_multiple_point_multiplicity_antisymmetric (A B : menne_qpoint V Q) :
  (forall v, (menne_multiplicity A v <= menne_multiplicity B v)%N) -> A = B.
Proof.
move=> order; apply: menne_qpoint_ext=> v.
have measure_A := @menne_multiple_point_mass_is_measure R V Q A.
have measure_B := @menne_multiple_point_mass_is_measure R V Q B.
have mono S : (mass A S <= mass B S)%E.
  rewrite /menne_multiple_point_mass !weighted_counting_measure_sum.
  by apply: nonnegative_sum_mono=> w _; rewrite lee_fin ler_nat.
have meas_singleton U : measure_measurable (mass U) [set v].
  rewrite /menne_multiple_point_mass.
  apply: weighted_counting_measure_measurable=> w; by rewrite lee_fin ler0n.
have A_split := (meas_singleton A) setT.
have B_split := (meas_singleton B) setT.
rewrite setTI setTD menne_multiple_point_mass_total in A_split.
rewrite setTI setTD menne_multiple_point_mass_total in B_split.
have compare : (mass B [set v] + mass A (~` [set v]) <= mass A [set v] + mass A (~` [set v]))%E.
  rewrite -A_split B_split.
  exact: (leeD (lexx (mass B [set v])) (mono (~` [set v]))).
have comp_finite : mass A (~` [set v]) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_A _)).
  apply: le_lt_trans (@measure_mono R V (mass A) measure_A _ setT (fun _ _ => I)) _.
  by rewrite menne_multiple_point_mass_total ltey.
apply/eqP; rewrite eqn_leq (order v) /=.
move: compare; rewrite (@menne_multiple_point_mass_atom R V Q A v) (@menne_multiple_point_mass_atom R V Q B v)
  -(fineK comp_finite) -!EFinD lee_fin lerD2r ler_nat.
by [].
Qed.

End MultiplePointOrderRigidity.
