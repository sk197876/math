(** Federer (1969), 4.2.2, p. 397, and 4.2.26, p. 431.
    At a fixed positive level, the actual raw images of
    rectifiable restrictions are continuous in ordinary mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentMassRepresentation
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentFiniteSums
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  AdmissibleDeformationImage AdmissibleDeformationChainImage
  DeformationTheoremWeight CubicalRetractionSymmetry
  NuDeformationCutoffIntegral NuDeformationRectifiableImageCutoffs
  NuDeformationLiftRectifiableCut NuDeformationLiftRawImages.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftRawCutComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation M m := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rep m :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectK m K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation UT := (current_domain R n Full).
Variables p i : nat.
Hypotheses (hp : (p <= n)%N) (hpi : (p <= i)%N) (hi : (i <= n)%N).
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation v := (@deformation_weight R n p a).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation vc := (@admissible_weight_continuous R n v hv).
Local Notation g d := (@deformation_map R n d a).
(** Source for [hfLiftRawCutComparison]: Federer 4.2.26, p. 431,
    the admissibility witness for the earlier deformation map. *)
Let hfLiftRawCutComparison := @deformation_map_admissible R n p i a hn hp hpi
  (leqW hi).
(** Source for [hgLiftRawCutComparison]: Federer 4.2.26, p. 431,
    the admissibility witness for the next deformation map. *)
Let hgLiftRawCutComparison := @deformation_map_admissible R n p i.+1 a hn hp
  (leqW hpi) hi.
Local Notation W := (admissible_domain v).
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p T hT r).
Local Notation push :=
  (@admissible_image R h2 n n v hv (g i) hfLiftRawCutComparison p).
Local Notation step :=
  (@admissible_chain_image R h2 n n v hv (g i) (g i.+1)
  hfLiftRawCutComparison hgLiftRawCutComparison p).

(** Source for [nu_deformation_cubical_cut_support_level]:
    the support after truncation is in the closed positive
    superlevel, as in Federer 4.2.2, p. 397. *)
Lemma nu_deformation_cubical_cut_support_level (T : C p) (hT : Rep p T) r :
  forall x, spt p (cut T hT r) x -> r <= v x.
Proof.
pose A := @current_slice_strict_superlevel R n Full v r.
pose hA := @current_slice_strict_superlevel_measurable R h2 n Full hFull
  v vc p T hT r.
exact: (@nu_admissible_restriction_support_level R h2 n p v hv T hT
  A hA r (fun _ hx => hx)).
Qed.

(** Source for [cut_mass_bound]: Federer 4.2.26, p. 431,
    restriction to a positive-level cut decreases ordinary mass. *)
Local Lemma cut_mass_bound (T : C p) (hT : Rep p T) r :
  (M p (cut T hT r) <= M p T)%E.
Proof.
pose A := @current_slice_strict_superlevel R n Full v r.
pose hA := @current_slice_strict_superlevel_measurable R h2 n Full hFull
  v vc p T hT r.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull T hT.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hT)).
rewrite /nu_deformation_superlevel_cut -/A -/hA
  (@current_measurable_restriction_mass R h2 n p Full hFull T hT A hA).
rewrite (current_represented_mass_total hT).
exact: (@measure_mono R UT mu hm A setT (subsetT A)).
Qed.

(** Source for [nu_deformation_raw_cut_mass_difference]:
    the fixed positive restriction and the affine images
    in Federer 4.2.2, p. 397, preserve ordinary mass
    approximation of a rectifiable lift in 4.2.26, p. 431. *)
Theorem nu_deformation_raw_cut_mass_difference
    (K : smooth_compact_set hNX Full) (T S : C p)
    (hT : Rep p T) (hS : Rep p S) r :
  RectK p K T -> RectK p K S -> 0 < r ->
  (M p (push (cut T hT r) - push (cut S hS r)) <=
    (r^-1 ^+ p)%:E * M p (T - S))%E /\
  (M p.+1 (step (cut T hT r) - step (cut S hS r)) <=
    (n%:R * (r^-1 ^+ p))%:E * M p (T - S))%E.
Proof.
move=> hTK hSK hr.
pose D := T - S.
have hDK : RectK p K D := rectifiable_current_subtract hTK hSK.
have hDM := rectifiable_current_finite_mass hDK.
pose hD := current_finite_mass_representation hDM.
have hDC : Rect p (cut D hD r).
  apply: nu_admissible_rectifiable_cutoff_rectifiable.
  by exists K.
have eD := @nu_deformation_rectifiable_cut_subtract R h2 n p v hv T S
  hT hS hD r (rectifiable_current_finite_mass hTK)
  (rectifiable_current_finite_mass hSK) hDM.
have hV P (hP : Rep p P) x : spt p (cut P hP r) x -> W x.
  move=> hx; exact: lt_le_trans hr
    (@nu_deformation_cubical_cut_support_level P hP r x hx).
have hTC : Rect p (cut T hT r).
  apply: nu_admissible_rectifiable_cutoff_rectifiable; by exists K.
have hSC : Rect p (cut S hS r).
  apply: nu_admissible_rectifiable_cutoff_rectifiable; by exists K.
have hTF := @nu_deformation_raw_rectifiable_trace R h2 n p a
  (cut T hT r) hTC (@hV T hT).
have hSF := @nu_deformation_raw_rectifiable_trace R h2 n p a
  (cut S hS r) hSC (@hV S hS).
have hDCM := cut_mass_bound hD r.
have hDCF := le_lt_trans hDCM hDM.
pose hDRep := current_finite_mass_representation hDCF.
have [hPush hStep] := @nu_deformation_raw_rectifiable_positive_mass
  R h2 n hn p i hp hpi hi a ha (cut D hD r) hDRep r hDC hr
  (@nu_deformation_cubical_cut_support_level D hD r).
split.
  rewrite -(@admissible_image_sub R h2 n n v hv (g i) hfLiftRawCutComparison
  p _ _ hTF hSF) -eD.
  apply: le_trans hPush _; apply: lee_wpmul2l hDCM.
  by rewrite lee_fin exprn_ge0 ?invr_ge0 ?ltW.
rewrite -(@admissible_chain_image_sub R h2 n n v hv
  (g i) (g i.+1) hfLiftRawCutComparison hgLiftRawCutComparison p _ _ hTF hSF)
  -eD.
apply: le_trans hStep _; apply: lee_wpmul2l hDCM.
by rewrite lee_fin mulr_ge0 ?ler0n ?exprn_ge0 ?invr_ge0 ?ltW.
Qed.
End NuDeformationLiftRawCutComparison.
