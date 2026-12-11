(** Federer (1969), 4.1.28, p. 385:
    condition (4) gives the finite mass needed
    in condition (5). The original summable
    Hausdorff density is sufficient; neither ambient
    Hausdorff local finiteness nor an extra
    representation hypothesis is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CurrentSpaces CurrentMassSealed CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  HausdorffMeasure MeasureUP MeasureRestriction
  RectifiableCurrentCharacterisationUP CurrentPartialDensityMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FiniteMassFromTangentDensity.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Variable U : set (R_n R n).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).

(** Source for [rectifiable_tangent_density_finite_mass]:
    the finite-mass part of the implication
    (4) to (5) in 4.1.28, p. 385.
    It follows directly from summability and
    the original integral action. *)
Theorem rectifiable_tangent_density_finite_mass (T : C) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  (@CurrentMass.value R h2 n m U hU T < +oo)%E.
Proof.
move=> [B [_ [_ [_ [eta [hLp [hAction _]]]]]]].
exact: (@current_partial_summable_density_finite_mass R h2 n m U hU
  (measure_restrict (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) B)
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) B)
  eta T hLp hAction).
Qed.

(** Source for [rectifiable_tangent_density_representation]:
    the actual variation and orienting field in
    4.1.28(5), p. 385, are available from
    condition (4). Apply the preceding finite-mass
    result and 4.1.7, p. 358. *)
Theorem rectifiable_tangent_density_representation (T : C) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  @is_integration_representable_current R h2 n m U hU T.
Proof.
move=> hDensity.
exact: (@current_finite_mass_representation R h2 n m U hU T
  (rectifiable_tangent_density_finite_mass hDensity)).
Qed.
End FiniteMassFromTangentDensity.
