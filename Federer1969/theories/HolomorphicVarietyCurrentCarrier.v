(** Federer (1969), 4.2.29, pp. 434–435. Construct the exact
    Hausdorff integral of the positive orientation on the
    selected components, and identify its support and
    normalized variation in the original current space. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  HermitianRealImaginary StandardHermitian HolomorphicCoordinateNorm
  ComplexNormUP ComplexEuclideanCoordinates HolomorphicVarietyGermUP
  HolomorphicSetDimension HolomorphicRegularLocusSealed EuclideanSubmanifoldUP
  ExteriorGrading ExteriorMaps ComplexOrientation CurrentDomain
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  IntegralCurrentClassesUP CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentOpenAmbientVariationSealed
  MeasureRestriction HausdorffMeasure MeasureAlmostBasic
  SubmanifoldOrientationUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldOrientationCurrentRepresentation
  SubmanifoldOrientationLocallyRectifiable
  SubmanifoldOrientationZeroRectifiable SubmanifoldOrientationNormalized
  HolomorphicChainUP HolomorphicRegularLocusManifold
  HolomorphicRegularOrientingField HolomorphicVarietyCurrentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicVarietyCurrentCarrier.
Variable R : realType.
Variables n m : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation cb := (hermitian_real_inner_product
  (@standard_hermitian_productP R n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Variables W U A S : set CX.
Hypothesis hA : @open CT A.
Hypothesis hU : @open CT U.
Hypothesis hSA : S `<=` A.
Hypothesis hAW : A `<=` W.
Hypothesis hUA : U `<=` A.
Hypothesis hS : @is_holomorphic_set_in R CX (inner_norm cb) hNC A S.
Hypothesis hDim : @holomorphic_set_dimension R n S = m.
Hypothesis hClU : W `&` @closure CT U `<=` A.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation L := (@HolomorphicRegularLocus.value R n m A S).
Local Notation LR := (unpair @^-1` L).
Local Notation M := (LR `&` UR).
Variable J : set X.
Local Notation B := (\bigcup_(a in J) @connected_component XT M a).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation p := (m+m)%N.
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) p)).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Local Notation Action z := (@is_submanifold_orientation_current
  R h2 (n+n) p WR hW B z).
Local Notation Rect := (@is_locally_rectifiable_current R h2 (n+n) WR hW p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p WR
  hW).
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Local Notation HM := (@hausdorff_measure R XT p).

(** Source for [holomorphic_variety_components_current]: the
    current Q given by 2m-dimensional Hausdorff measure restricted
    to B, oriented by zeta,
    in Federer 4.2.29, pp. 434–435, with its exact density
    and measure, prior to the boundary-support argument. *)
Theorem holomorphic_variety_components_current :
  exists (zeta : BT -> VT) (Q : C) (hQ : Rep Q),
    @is_submanifold_orienting_field R h2 (n+n) p B zeta /\
    (forall b, Positive (zeta b)) /\ Action zeta Q /\ Rect Q /\
    @is_holomorphic_chain_positive R n h2 W hW U m Q /\
    @current_support R h2 (n+n) WR hW p Q `<=` @closure XT B /\
    @CurrentOpenAmbientVariation.value R h2 (n+n) p WR hW Q hQ =
      measure_restrict HM B.
Proof.
have [hOpen [hSub [hBM _]]] := @holomorphic_regular_components_geometry
  R n m U A S hU J.
have hBW : B `<=` WR.
  move=> x hx; exact: (@hAW (unpair x) (@hUA (unpair x) (hBM x hx).2)).
have hFinite := @holomorphic_regular_components_locally_finite
  R n m W U A S hA hU hSA hS hDim hClU J.
have [eta [hEta [hPos _]]] := @holomorphic_regular_orienting_field
  R n m h2 L (@holomorphic_regular_locus_manifold R n m A S).
have [zeta [hField hZPos]] : exists zeta : BT -> VT,
    @is_submanifold_orienting_field R h2 (n+n) p B zeta /\
    forall b, Positive (zeta b).
  have [O [hO e]] := hOpen.
  rewrite e.
  exists (@submanifold_orientation_restriction R h2 (n+n) p LR O eta).
  split; first exact: (@submanifold_orientation_restriction_laws
    R h2 (n+n) p LR O eta hO hEta).
  by move=> b; exact: hPos (submanifold_orientation_patch_inclusion b).
pose Q := @SubmanifoldOrientationCurrent.value R h2 (n+n) p WR hW B zeta
  hBW hSub hFinite hField.
have hAction := @SubmanifoldOrientationCurrent.laws R h2 (n+n) p WR hW B
  zeta hBW hSub hFinite hField.
have hQ := @submanifold_orientation_integration_representable
  R h2 (n+n) p WR hW B zeta hBW hSub hFinite hField Q hAction.
have hQRect : Rect Q := @submanifold_orientation_current_any_locally_rectifiable
  R h2 (n+n) p WR hW B zeta Q hSub hBW hFinite hField hAction.
have hSup := @submanifold_orientation_current_closure_support R h2 (n+n) p
  WR hW B zeta Q hAction.
have [hMu hDensity] := @submanifold_orientation_current_normalized R h2
  (n+n) p WR hW B zeta Q hAction hBW hSub hFinite hField hQ.
exists zeta, Q, hQ; split=> //; split=> //; split=> //; split=> //.
split; last by split.
exists hQ.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws
    R h2 (n+n) p WR hW Q hQ)).
apply: (measure_almost_everywhere_mono hm _ hDensity)=> x [b [_ hX]] _.
by rewrite hX; exact: hZPos b.
Qed.
End HolomorphicVarietyCurrentCarrier.
