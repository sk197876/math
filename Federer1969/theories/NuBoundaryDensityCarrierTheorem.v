(** Federer (1969), 4.2.15, p. 412, lines 25--30, modulo nu on
    p. 431. Apply the integral-geometric null criterion to the
    small-density result and refine to disjoint compact charts. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentSlicesUP
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasurePushforward MeasureRestriction MetricDensities
  LebesgueScalarMeasure EuclideanLebesgueDimensions EuclideanBallVolume
  OrthogonalProjectionProbability EuclideanProjectionSpace
  ProjectedVolumeMeasurability IntegralGeometricMeasure
  IntegralGeometricNullSets
  GeometricHausdorffNullComparison TopologicalBorel HausdorffMeasure
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuSplit
  DeformationTheoremStatement NuDeformationStatement NuDeformationClasses
  NuDeformationTranslationVariation BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement RectifiableCompactChartsUP
  NuBoundaryDensityCarrier NuDeformationIntegralGeometricScaled.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityCarrierTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation rectMod p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation Ball x r := (@current_slice_closed_sublevel R n Full
  (ball_distance x) r).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable j : nat.
Hypothesis hmn : (j.+1 <= n)%N.
Variable T : C j.+1.
Local Notation Src := (R_n R j.+1).
Local Notation mu := (@nu_deformation_variation R h2 n nu j.+1 T).

(** Source for [nu_boundary_density_chart_carrier]:
    the carrier step of Federer 4.2.15, p. 412, using the modular
    null-variation criterion of (4.2.14)^nu, p. 431. *)
Theorem nu_boundary_density_chart_carrier :
  (0 < nu)%N -> gif j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  Cong j (bd j T) 0 ->
  (forall x : X, measure_almost_everywhere L1 [set r | 0 < r ->
    rectMod j (bd j (part j.+1 (Ball x r) T))]) ->
  exists (K : nat -> set Src) (psi : nat -> Src -> X),
    (forall i, @is_uniform_compact_rectifiable_chart R j.+1 n 2
      (K i) (psi i)) /\
    (forall i q, i <> q -> (psi i @` K i) `&` (psi q @` K q) = set0) /\
    mu (~` \bigcup_i (psi i @` K i)) = 0%E.
Proof.
move=> hNu hT hMT hCycle hRect.
apply: (@nu_boundary_density_chart_carrier_of_null_variation R h2 n nu
  j hmn T hNu hT hMT hCycle hRect) => E hE.
exact: (@federer_4_2_26_integral_geometric_null_variation R h2 n nu j T hmn E
  hNu hT hMT hE).
Qed.
End NuBoundaryDensityCarrierTheorem.
