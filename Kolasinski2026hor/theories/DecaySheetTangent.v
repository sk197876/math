(** Kolasiński, Lemma 9.15. The approximate tangent directions
    of a dominated sheet measure lie in those of the varifold
    weight. At points where both are k-dimensional, they agree. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureBasic MeasureRestriction
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion MetricDensityMonotonicity
  GrassmannSubspaces ModuleQuotient SubspaceCarrier GrassmannDimensionInclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.

Section DecaySheetTangent.
Variables (R : realType) (E : lmodType R) (N : E -> R) (hN : is_real_norm N).
Local Notation X := (real_norm_metric_space hN).
Variables (k : nat) (mu nu : set X -> \bar R) (a : X).
Local Notation tangent rho := (measure_approximate_tangent_cone hN rho k a).

Lemma mk2_9_15_sheet_tangent_inclusion :
  is_measure mu -> is_measure nu -> (forall B, (mu B <= nu B)%E) -> tangent mu `<=` tangent nu.
Proof.
move=> measure_mu measure_nu dominates v tangent_v.
have positive := (@measure_approximate_tangent_directional_criterion R E N hN mu k a v measure_mu).1 tangent_v.
apply: (@measure_approximate_tangent_directional_criterion R E N hN nu k a v measure_nu).2=> e e0.
pose D := approximate_direction_cone N a v e.
have restricted B : (measure_restrict mu D B <= measure_restrict nu D B)%E := dominates (D `&` B).
have density := (@metric_densities_monotone R X k _ _ a restricted).2.
exact: lt_le_trans (positive e e0) density.
Qed.

Theorem mk2_9_15_sheet_tangent_agreement (P Q : G E k) :
  is_measure mu -> is_measure nu -> (forall B, (mu B <= nu B)%E) ->
  tangent mu = grassmann_val P -> tangent nu = grassmann_val Q -> tangent mu = tangent nu.
Proof.
move=> measure_mu measure_nu dominates plane_mu plane_nu.
have included := mk2_9_15_sheet_tangent_inclusion measure_mu measure_nu dominates.
rewrite plane_mu plane_nu in included *.
apply/seteqP; split=> v.
- exact: (grassmann_equal_dimension_inclusion included v).1.
exact: (grassmann_equal_dimension_inclusion included v).2.
Qed.

End DecaySheetTangent.
