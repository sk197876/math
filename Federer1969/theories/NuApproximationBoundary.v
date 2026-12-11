(** Federer (1969), 4.2.19, p. 416, for (4.2.20)^nu
    on p. 432. A modular polyhedral boundary is null
    for the mass of a balanced higher-degree lift and
    is fixed modulo nu by maps fixing its modular support. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentFlatLipschitzPushforwardSealed
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuMass
  FlatChainsModNuPolyhedral NuRepresentativeDefinition NuDeformationStatement
  NuDeformationClasses
  DeformationTheoremNull PolyhedralStraighteningGoodPoints
  MeasureUP MeasureBasic MeasureAlmostBasic HausdorffMeasure
  NuStraighteningSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation PolyMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation Bal m := (@nu_representative R h2 n Full hFull nu m).
Local Notation Rep m := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Var m S hS := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull S hS).
Local Notation Push m f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f (fun _ _ => I) hf T hT).

(** Source for [nu_approximation_polyhedral_hausdorff_null]:
    the null exceptional set in Federer 4.2.19, p. 416,
    for the analogous modular approximation on p. 432. *)
Lemma nu_approximation_polyhedral_hausdorff_null j (B : C j) :
  PolyMod j B -> @hausdorff_measure R E j.+1 (sup j B) = 0%E.
Proof.
move/nu_deformation_poly_class_lift => [_ [P [hPoly hBP]]].
have hPIF := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable (integral_polyhedral_current_is_integral
  hPoly)).
have [coords hCoords] := @deformation_polyhedral_plane_cover R h2 n j P
  (integral_polyhedral_current_is_real_polyhedral hPoly).
rewrite (nu_straightening_support_congruent hBP).
apply: (measure_null_subset (@hausdorff_measure_is_measure R E j.+1) _
  (@straightening_plane_cover_null R n j j.+1 coords (ltnSn j))).
move=> x hx; apply: hCoords.
exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu j P hPIF x hx).
Qed.

(** Source for [nu_approximation_boundary_variation_null]: the
    balanced lift does not charge the lower-dimensional modular
    boundary support, as required in Federer 4.2.19, p. 416. *)
Lemma nu_approximation_boundary_variation_null j (T S : C j.+1) (hS : Rep
  j.+1 S) :
  Bal j.+1 S -> PolyMod j (bd j T) -> Var j.+1 S hS (sup j (bd j T)) = 0%E.
Proof.
move=> hBalanced hPoly.
have hZ := nu_approximation_polyhedral_hausdorff_null hPoly.
have hM := @nu_representative_bound R h2 n Full hFull nu j.+1 S hBalanced
  hS (sup j (bd j T)).
rewrite hZ mule0 in hM.
apply/eqP; rewrite eq_le hM /=.
exact: measure_nonnegative
  (@current_open_ambient_variation_measure R h2 n j.+1 Full hFull S hS) _.
Qed.

End NuApproximationBoundary.
