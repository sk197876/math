(** Federer (1969), 4.2.29, pp. 434–435. Transfer the compact
    Hausdorff bounds of 3.4.12 to the paired real coordinates
    used by the regular-locus current. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP NormBoundedLinearTopology HolomorphicCoordinateNorm
  ComplexNormUP HermitianRealImaginary StandardHermitian
  StandardHermitianCoordinates
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology
  HolomorphicGrowthRepresentative HolomorphicVarietyGermUP
  HolomorphicSetDimension
  HolomorphicRegularLocusSealed Federer3412GlobalCompactMass
  Federer3412GlobalSingularMass EuclideanClosedSupportTubeNorm
  InnerOwnNormTopology MetricIsometricImageGeometry
  HausdorffMeasure HausdorffIsometricBijection HausdorffDimensionDrop
  MeasureUP MeasureBasic MeasureAlmostBasic SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicVarietyCurrentMeasure.
Variable R : realType.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation cb := (hermitian_real_inner_product
  (@standard_hermitian_productP R n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation CI := (inner_metric_space cb).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation HM k := (@hausdorff_measure R XI k).

(** Source for [holomorphic_paired_hausdorff]: the Hausdorff
    measures in Federer 4.2.29, p. 435 agree on all sets under
    the exact original real coordinates of 3.4.12. *)
Lemma holomorphic_paired_hausdorff k (D : set X) :
  HM k D = @hausdorff_measure R CI k (unpair @` D).
Proof.
symmetry; exact: (@hausdorff_bijective_isometry_invariance R XI CI
  unpair pair (@complex_from_real_coordinatesK R n)
  (@complex_real_coordinatesK R n) (@complex_paired_metric_isometry R n) k D).
Qed.

Variables A S : set CX.
Hypothesis hA : @open CT A.
Hypothesis hSA : S `<=` A.
Hypothesis hS : @is_holomorphic_set_in R CX (inner_norm cb) hNC A S.
Local Notation AR := (unpair @^-1` A).
Local Notation SR := (unpair @^-1` S).

(** Source for [compact_pair_image]: compactness of the regular carrier in
  paired coordinates, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma compact_pair_image (K : set X) :
  @compact XT K -> @compact CI (unpair @` K).
Proof.
move=> hK.
have hKI := (inner_norm_compact_topology_iff hB K).1 hK.
exact: continuous_compact (continuous_subspaceT
  (@metric_isometric_map_continuous R XI CI unpair
    (@complex_paired_metric_isometry R n))) hKI.
Qed.

(** Source for [pair_carrier_intersection]: the exact regular carrier in
  paired coordinates, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma pair_carrier_intersection (K : set X) (D : set CX) :
  unpair @` (K `&` (unpair @^-1` D)) = (unpair @` K) `&` D.
Proof.
apply/seteqP; split.
- by move=> y [x [hK hD] <-]; split; [exists x | exact hD].
move=> y [[x hK <-] hD]; by exists x; split.
Qed.

(** Source for [holomorphic_variety_paired_compact_mass]:
    the carrier of the oriented integration in Federer 4.2.29,
    p. 434 has locally finite mass on the holomorphic domain. *)
Lemma holomorphic_variety_paired_compact_mass m (K : set X) :
  @holomorphic_set_dimension R n S = m -> @compact XT K -> K `<=` AR ->
  (HM (m+m)%N (K `&` SR) < +oo)%E.
Proof.
move=> hm hK hKA.
have hImageA : (unpair @` K) `<=` A by move=> a [x hx <-]; exact: hKA x hx.
rewrite holomorphic_paired_hausdorff pair_carrier_intersection.
exact: (@federer_3_4_12_global_compact_mass R n A S (unpair @` K) m
  hA hSA hS hm (compact_pair_image hK) hImageA).
Qed.

(** Source for [holomorphic_variety_paired_singular_null]:
    the singular set has zero Hausdorff measure in degrees
    (2m-1) and (2m), as used in Federer 4.2.29, p. 435. *)
Theorem holomorphic_variety_paired_singular_null j k :
  @holomorphic_set_dimension R n S = j.+1 -> (j+j < k)%N ->
  HM k (unpair @^-1` (S `\` @HolomorphicRegularLocus.value R n j.+1 A S)) = 0%E.
Proof.
move=> hDim hk.
pose D := S `\` @HolomorphicRegularLocus.value R n j.+1 A S.
have hARO : @open XT AR := (@continuousP XT CT unpair).1
  (@complex_from_real_coordinate_hom_continuous R n) A hA.
have hARI x : AR x -> norm_domain_interior NX AR x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX AR x).2.
  exact: open_nbhs_nbhs (conj hARO hx).
have [K hK] := @smooth_compact_exhaustion_exists R X NX hNX (n+n)
  (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) AR hARI.
pose F (i : nat) := smooth_compact_carrier (K i) `&` (unpair @^-1` D).
have hNull i : HM k (F i) = 0%E.
  pose Ki := smooth_compact_carrier (K i).
  have hImageA : (unpair @` Ki) `<=` A.
    by move=> a [x hx <-]; exact: (smooth_compact_in_domain (K i) x hx).
  have hMass := @federer_3_4_12_global_compact_singular_mass R n A S
    (unpair @` Ki) j hA hSA hS hDim
    (compact_pair_image (smooth_compact_is_compact (K i))) hImageA.
  apply: (@hausdorff_finite_mass_higher_degree_zero R XI (j+j) k (F i) hk).
  by rewrite holomorphic_paired_hausdorff pair_carrier_intersection.
have hCover : (unpair @^-1` D) `<=` \bigcup_i F i.
  move=> x hx.
  have hxAR : AR x := @hSA (unpair x) hx.1.
  pose C := @smooth_compact_singleton R X NX hNX AR x hxAR.
  have [i [V [_ [hCV hVK]]]] := smooth_compact_exhaustion_neighbourhood hK C.
  exists i; first exact I.
  exact: conj (hVK x (hCV x (erefl x))) hx.
have hAll := @measure_null_countable_union R XI nat (HM k)
  (@hausdorff_measure_is_measure R XI k) setT F (countableP _)
  (fun i _ => hNull i).
exact: (@measure_null_subset R XI (HM k) (@hausdorff_measure_is_measure R XI k)
  _ _ hCover hAll).
Qed.
End HolomorphicVarietyCurrentMeasure.
