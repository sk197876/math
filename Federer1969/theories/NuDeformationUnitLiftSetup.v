(** Federer (1969), 4.2.26, pp. 424, 426 and 431.
    Fix one compact and one excluded null set for the
    two possible ordinary lifts in a given degree. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  CurrentIntegrationCriterion
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralCurrentUnionInclusions
  RectifiableCurrentApproximationUP PolyhedralCurrentUnion
  CubicalRetraction CubicalRetractionSymmetry EuclideanLebesgueDimensions
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic FlatChainsModNuCongruence
  FlatChainsModNuPolyhedral
  FlatChainsModNuSize DeformationTheoremTranslation NuDeformationStatement
  NuDeformationTranslationIntegral NuDeformationUnitClassLifts
  NuDeformationUnitClassEvents NuDeformationUnitLiftIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitLiftSetup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu p : nat.
Local Notation C := (@current_space R h2 n Full hFull p).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation rep := (@is_integration_representable_current R h2 n p Full
  hFull).
Local Notation RectIn J :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull J).
Local Notation IntIn J :=
  (@is_integral_current_supported_in R h2 n Full hFull p J).
Local Notation Poly := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation rectMod := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation polyMod := (@nu_deformation_in_class R h2 n nu p
  (@nu_polyhedral_classes R h2 n Full hFull nu p)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable T : C.

(** Source for [nu_deformation_class_lift_setup]:
    the two possible ordinary representatives and their
    null sets in the proof of Federer 4.2.26, p. 431.
    A single compact can be used for both congruences
    by the monotonicity on p. 424. *)
Lemma nu_deformation_class_lift_setup :
  (0 < n)%N -> (p <= n)%N ->
  exists (J : Index) (U V : C) (hU : rep U) (hV : rep V) (N : set E),
    RectIn J U /\ IntIn J V /\ Poly V /\
    (rectMod T -> Fnu J (T - U) = 0%E) /\
    (polyMod T -> Fnu J (T - V) = 0%E) /\
    Leb N = 0%E /\
    (forall a, Cube a -> ~ N a ->
      (W (@deformation_variation R h2 n p U hU) p a < +oo)%E /\
      (W (@deformation_variation R h2 n p V hV) p a < +oo)%E /\
      (forall x, @current_support R h2 n Full hFull p V x ->
        0 < @cubical_retraction_weight R n p (x + a))).
Proof.
move=> hn hp.
have [U [hUR hUE]] := @nu_deformation_optional_rectifiable_lift R h2 n nu p T.
have [V [hVP hVE]] := @nu_deformation_optional_polyhedral_lift R h2 n nu p T.
have [hU [N1 [hN1 hWU]]] := @nu_deformation_rectifiable_lift_event R h2 n
  p U hn hp hUR.
have [N2 [hN2 hWV]] := @nu_deformation_polyhedral_lift_event R h2 n p V hVP.
have [KU hKU] := hUR.
have [KV hKV] := @integral_polyhedral_current_is_integral R h2 n p Full hFull
  V hVP.
have hVR : @is_rectifiable_current R h2 n Full hFull p V.
  by exists KV; exact: integral_current_is_rectifiable_supported hKV.
have [hV [N3 [hN3 hWV']]] := @nu_deformation_rectifiable_lift_event R h2 n
  p V hn hp hVR.
have [JU hJU] := @nu_deformation_optional_congruence_index R h2 n nu p T U
  (rectMod T) hUE.
have [JV hJV] := @nu_deformation_optional_congruence_index R h2 n nu p T V
  (polyMod T) hVE.
pose J := smooth_compact_union (smooth_compact_union KU KV)
  (smooth_compact_union JU JV).
have hUK : car KU `<=` car J by move=> x hx; left; left.
have hVK : car KV `<=` car J by move=> x hx; left; right.
have hUS : car JU `<=` car J by move=> x hx; right; left.
have hVS : car JV `<=` car J by move=> x hx; right; right.
exists J, U, V, hU, hV, ((N1 `|` N2) `|` N3).
split.
  exact: (@rectifiable_current_compact_monotone R h2 n Full hFull KU J hUK p
  U hKU).
split.
  exact: (@integral_current_compact_monotone R h2 n Full hFull KV J hVK p V
  hKV).
split=> //; split.
  move=> h; exact: (@nu_deformation_zero_size_enlarge R h2 n nu p T U JU J
    hUS (hJU h)).
split.
  move=> h; exact: (@nu_deformation_zero_size_enlarge R h2 n nu p T V JV J
    hVS (hJV h)).
split.
  have hm := euclidean_lebesgue_is_measure R n.
  exact: (measure_null_union hm (measure_null_union hm hN1 hN2) hN3).
move=> a ha hAvoid.
have hA1 : ~ N1 a by move=> h; apply: hAvoid; left; left.
have hA2 : ~ N2 a by move=> h; apply: hAvoid; left; right.
have hA3 : ~ N3 a by move=> h; apply: hAvoid; right.
exact: (conj (hWU a ha hA1).1 (conj (hWV' a ha hA3).1 (hWV a hA2))).
Qed.
End NuDeformationUnitLiftSetup.
