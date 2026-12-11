(** Federer (1969), 4.1.28, pp. 384–386:
    assemble all five original conditions
    and the final actual-variation identity.
    Positive degree retains the approximate-tangent
    convention of 3.2.16, p. 252.
    The project's zero-degree extensions have
    separate boundary regressions. The preceding
    series proof retains the published erratum's
    j>1 estimate and nonzero-carrier trim
    for p. 386, lines 2–6. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  IntegralCurrentClassesUP RectifiableCurrentCharacterisationUP
  RectifiableEveryInteriorIndex SingleChartEveryInteriorIndex
  RectifiableSingleUnsignedChart RectifiableIntegerTangentEquivalence
  IntegerTangentDensityNormalised NormalisedRectifiableIntegerTangentDensity
  RectifiableTangentDensityFiniteMass IntegerTangentDensityActualVariation
  CurrentOpenAmbientVariationSealed HausdorffMeasure MeasureDensity MetricDensities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OriginalFiveConditions.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable T : @current_space R h2 n U hU m.
Hypothesis hCompact : @compact XT (@current_support R h2 n U hU m T).
Hypothesis hPositive : (0<m)%N.
Local Notation P1 := (@is_rectifiable_current R h2 n U hU m T).
Local Notation P2 := (@is_every_interior_index_rectifiable_current R h2 n m U hU T).
Local Notation P3 := (@is_single_chart_mass_approximable_current R h2 n m U hU T).
Local Notation P4 := (@is_integer_tangent_density_current R h2 n m U hU T).
Local Notation P5 := (@is_integer_normalised_rectifiable_current R h2 n m U hU T).

(** Source for [federer_4_1_28]: all
    five conditions in 4.1.28,
    pp. 384–385, with the proof
    on pp. 385–386 and the published
    p. 386 corrections. Every original
    compact index, unsigned source R^m,
    Hausdorff partial density and actual
    normalized orientation is retained. Finite
    mass and density identities are proved
    consequences, rather than extra hypotheses. *)
Theorem federer_4_1_28 :
  (P1 <-> P2) /\ (P1 <-> P3) /\ (P1 <-> P4) /\ (P1 <-> P5).
Proof.
have h13 : P1 -> P3 :=
  @rectifiable_current_single_unsigned_chart R h2 n m U hU hPositive T.
have h32 : P3 -> P2 :=
  @single_chart_every_interior_index_rectifiable R h2 n m U hU T.
have h21 : P2 -> P1 :=
  @rectifiable_every_interior_index R h2 n m U hU T hCompact.
have h14 : P1 <-> P4 :=
  @rectifiable_integer_tangent_equivalence R h2 n m U hU T hPositive hCompact.
have h45 : P4 -> P5 :=
  @integer_tangent_density_normalised_rectifiable R h2 n m U hU T hCompact.
have h54 : P5 -> P4 :=
  @integer_normalised_rectifiable_tangent_density R h2 n m U hU T hCompact hPositive.
split.
- split; last exact h21.
  move=> h1; exact: h32 (h13 h1).
split.
- split; first exact h13.
  move=> h3; exact: h21 (h32 h3).
split; first exact h14.
split.
- move=> h1; exact: h45 (h14.1 h1).
- move=> h5; exact: h14.2 (h54 h5).
Qed.

(** Source for [rectifiable_current_integration_representable]:
    representability implicit in condition (5)
    and in the final measure formula
    of 4.1.28, p. 385. It
    follows from the original condition (4)
    and is not an added premise
    of the characterization. *)
Theorem rectifiable_current_integration_representable :
  P1 -> @is_integration_representable_current R h2 n m U hU T.
Proof.
move=> hRect.
have h4 := (@rectifiable_integer_tangent_equivalence R h2 n m U hU
  T hPositive hCompact).1 hRect.
exact: (@rectifiable_tangent_density_representation R h2 n m U hU T h4).
Qed.

(** Source for [rectifiable_current_original_metric_density]:
    the final displayed identity of
    4.1.28, p. 385. The actual
    ambient variation is Hausdorff measure
    weighted by its own original partial
    metric density on every set. Representation
    evidence only types the already defined
    measure; its existence is proved above. *)
Theorem rectifiable_current_original_metric_density
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  P1 ->
  let H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m in
  let Gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  Gamma = measure_with_density H (@metric_density R XT m Gamma).
Proof.
move=> hRect.
have h4 := (@rectifiable_integer_tangent_equivalence R h2 n m U hU
  T hPositive hCompact).1 hRect.
exact: (@integer_tangent_density_actual_variation R h2 n m U hU T hT hCompact h4).
Qed.
End OriginalFiveConditions.
