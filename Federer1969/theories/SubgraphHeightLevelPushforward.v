(** Federer (1969), 4.5.9 (12), p. 489. The signed top slice's
    horizontal field gives the smooth image of the original
    characteristic current of the superlevel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology Hom Bilinear
  ModuleQuotient
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  ExteriorGrading FiniteCoordinates FiniteExteriorPowers
  AlternatingDual AlternatingPairing
  NormClassOneUP NormRegularity LinearSubspaceRepresentationUP
  AlternatingForms ExteriorMaps
  SmoothCompactSet SmoothCompactImage
  SmoothFunctionSupport SmoothTestSubspaces SmoothTestSpaces
  SmoothTestEvaluation SmoothFormPullbackUP
  SmoothFormPullbackSealed CurrentSpaces CurrentPointEvaluation
  CurrentTestSupportValueZero CurrentCartesianAffineSlice
  CurrentPushforwardUP CurrentPushforwardSealed
  CurrentRectifiableSourceUP OpenEuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions InnerOwnNormTopology HausdorffMeasure
  HausdorffClosedCoverAgreement BorelRegularMeasureUP TopologicalBorel
  BorelFamilyBasic
  MeasureUP MeasurableFunctionUP MeasureSubsetIntegral MeasureRestriction
  MeasureIntegralUP
  RestrictedIntegralIdentity RestrictedTotalLone
  RadonWeightedPushforwardIntegral
  SummableRealFunctionUP TotalScalarCutoff
  NormalTopStatement NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentHead
  SubgraphCurrentRegionBorel
  SubgraphHeightSliceGeometry SubgraphHeightEmbedPushforward
  SubgraphHeightSliceMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ereal_scope.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightLevelPushforward.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R)%R != 0%R.
Variable n : nat.
Variable f : R_n R n -> R.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NX := (real_norm_metric_space hNX).
Local Notation NZ := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation hH := (@hausdorff_measure_is_measure R IX n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation B s := (@subgraph_height_superlevel R n f s).
Local Notation W s := (@subgraph_height_fibre R n f s).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation D := (@current_test_space R h2 N setT hU n).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation hEX := (@current_smooth_space_laws R h2 N setT hU n).
Local Notation tvZ := (@current_test_value R h2 n setT hV n).
Local Notation tvX := (@current_test_value R h2 N setT hU n).
Local Notation cvZ := (@current_value R h2 n setT hV n).
Local Notation cvX := (@current_value R h2 N setT hU n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation q s := (@subgraph_height_embed R n s).
Local Notation push s := (@subgraph_height_embed_pushforward R h2 n n s).
Local Notation pull s := (@SmoothFormPullback.operator R h2 n N n setT
  setT hV hU (q s) (@subgraph_height_embed_image R n s)
  (@subgraph_height_embed_smooth R n s)).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation horiz := (exterior_power_map (hom_as_linear iota) n top).
(** Source for [subgraph_height_fibre_field]: the horizontal
    coordinate n-vector on the literal fibre in Federer 4.5.9(12),
    p. 489. It is zero outside G and off the correct height. *)
Definition subgraph_height_fibre_field (s : R) (x : X) :=
  if pselect (W s x) then horiz else 0.

Hypothesis hf : is_measure_measurable_function Leb (real_total_integrand f).

(** Source for [subgraph_height_level_current]: the original
    coordinate-oriented characteristic current E^n restricted to
    {f >= s} in Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_level_current (s : R) : C :=
  @open_euclidean_characteristic_current R h2 n setT hV (B s)
    (@subgraph_height_superlevel_measurable R n f s hf).
Local Notation L := subgraph_height_level_current.

(** Source for [subgraph_height_fibre_hausdorff_measurable]: the
    Borel G intersected with the plane Y=s is Hausdorff measurable
    for the sliced field of Federer 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_fibre_hausdorff_measurable (s : R) :
  measure_measurable H (W s).
Proof.
have hOpen := @subgraph_current_height_open R n s.
have hClosed : closed [set x : IX | Y x = s].
  have e : [set x : IX | Y x = s] =
      ~` ([set x : IX | (s%:E < (Y x)%:E)%E] `|`
          [set x : IX | ((Y x)%:E < s%:E)%E]).
    apply: funext=> x; apply: propext.
    rewrite /= !lte_fin; split.
    - by move=> ->; rewrite !ltxx; case.
    - move=> h; case: (ltgtP (Y x) s) => // hs; exfalso;
        apply: h; [right | left] => //.
  rewrite e closedC.
  exact: openU hOpen.1 hOpen.2.
apply: (@borel_regular_borel_measurable R IX H hH
  (@hausdorff_measure_borel_regular R IX n)).
apply: (borel_family_binary_intersection (borel_sets_family IX)).
- exact: subgraph_current_region_borel.
- exact: closed_borel_set hClosed.
Qed.

(** Source for [subgraph_height_compact_pullback]: the affine
    height embedding's pullback is compactly supported above
    the projection of the target test's support, as required in
    Federer 4.1.7, p. 359, for 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_compact_pullback (s : R) (phi : D) :
  exists eta : @current_test_space R h2 n setT hV n,
    forall x, tvZ eta x =
      ev (pull s (smooth_test_inclusion hEX phi)) x.
Proof.
pose E := pull s (smooth_test_inclusion hEX phi).
have [K hK] := smooth_test_support_bound hEX phi.
pose J := @smooth_compact_image R X Z
  (inner_norm (@euclidean_inner_productP R N))
  (inner_norm (@euclidean_inner_productP R n)) hNX hNZ
  setT setT p (@subgraph_height_projection_image R n)
  (norm_class_continuous (@subgraph_height_projection_smooth R n 0%N)) K.
have hValue x : ev E x = A_m_dual (hom_as_linear iota) (tvX phi (q s x)).
  rewrite /E (smooth_form_pullback_values (@SmoothFormPullback.laws
    R h2 n N n setT setT hV hU (q s) (@subgraph_height_embed_image R n s)
    (@subgraph_height_embed_smooth R n s)) (x := x) _ I
    (@current_cartesian_affine_slice_differential R n 1 setT hV
      [ffun => s] x I)).
  by [].
have hSupport : smooth_compact_support_subspace hEZ E.
  exists J; apply: (smooth_function_compact_support_iff hEZ J E).2=> x hx.
  rewrite hValue.
  have hQ : ~ smooth_compact_carrier K (q s x).
    move=> h; apply: hx; exists (q s x); first exact: h.
    exact: subgraph_height_embed_projection.
  by rewrite (@current_test_value_outside_support_bound R h2 N n
    setT hU phi (smooth_compact_carrier K) hK _ hQ) linear0.
have [eta hEta] := subspace_representation_full (smooth_test_space_laws hEZ)
  hSupport.
exists eta=> x.
change (ev (smooth_test_inclusion hEZ eta) x = ev E x).
by rewrite hEta.
Qed.

(** Source for [subgraph_height_level_pushforward_source]: the
    horizontal field on the actual height fibre induces the
    smooth image of the base characteristic current in the first
    display of Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_level_pushforward_source (s : R) :
  @is_current_rectifiable_source R h2 N n setT hU
    (subgraph_height_fibre_field s) (push s (L s)).
Proof.
move=> phi.
have [eta hEta] := subgraph_height_compact_pullback s phi.
have hAct := @CurrentPushforward.laws R h2 n N n setT setT hV hU (L s)
  (q s) (@subgraph_height_embed_image R n s)
  (@subgraph_height_embed_smooth R n s)
  (@subgraph_height_embed_proper R h2 n n s (L s)).
have eValue : cvX (push s (L s)) phi = cvZ (L s) eta.
  apply: hAct; exists (setT : set NZ); split; first exact: openT.
  split; first exact: subsetT.
  split; first exact: subsetT.
  by move=> x _; rewrite -hEta.
rewrite eValue.
have hSource := @open_euclidean_characteristic_current_action R h2 n setT
  hV (B s) (@subgraph_height_superlevel_measurable R n f s hf) eta.
pose g : X -> R := fun x => pairing horiz (tvX phi x).
have he : (fun x => pairing top (tvZ eta x)) = (fun x => g (q s x)).
  apply: funext=> x.
  rewrite hEta (smooth_form_pullback_values (@SmoothFormPullback.laws
    R h2 n N n setT setT hV hU (q s) (@subgraph_height_embed_image R n s)
      (@subgraph_height_embed_smooth R n s)) (x := x) _ I
      (@current_cartesian_affine_slice_differential R n 1 setT hV
        [ffun => s] x I)).
  exact: A_m_dual_pairing.
rewrite he in hSource.
have hI := (@restricted_integral_zero_extension_iff R Z Leb
  (euclidean_lebesgue_is_measure R n) (B s) _ _
  (@subgraph_height_superlevel_measurable R n f s hf)).2 hSource.
have hP := (@real_total_pushforward_integral_iff R Z X
  (measure_restrict Leb (B s))
  (measure_restrict_is_measure (euclidean_lebesgue_is_measure R n) (B s))
  (q s) g hI.1 _).1 hI.
have eH : @hausdorff_measure R NX n = H.
  apply: funext=> A; exact: inner_own_norm_hausdorff.
rewrite -(@subgraph_height_fibre_measure_pushforward R n f s hf) eH in hP.
have hF := (@restricted_real_integral_cutoff_iff R X H hH (W s)
  g _ (subgraph_height_fibre_hausdorff_measurable s)).1 hP.
have -> : (fun x => pairing (subgraph_height_fibre_field s x)
    (tvX phi x)) = total_scalar_cutoff (W s) g.
  apply: funext=> x; rewrite /subgraph_height_fibre_field.
  case: (pselect (W s x))=> hx.
  - by rewrite total_scalar_cutoff_on //.
  - by rewrite total_scalar_cutoff_off // (bil0l (@pairing_bilinear R X R^o n)).
exact: hF.
Qed.
End SubgraphHeightLevelPushforward.
