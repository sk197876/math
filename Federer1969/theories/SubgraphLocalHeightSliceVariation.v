(** Federer (1969), 4.5.9 (13), p. 489. The compact Borel form of
    4.3.2(2) gives the slice variation integral on each plateau
    of a compact cutoff for the locally normal ambient current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentDomain CurrentSpaces CurrentDegreeTransport CurrentIntegrationCriterion
  NormalCurrentsUP CurrentMassSealed CurrentContraction
  CurrentRepresentableSmoothProducts
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality PartialFunctionBasic
  ExtendedRealOrderTopology TopologicalBorel SmoothTestSpaces SmoothCompactSet
  AlternatingZero FlatCurrentsUP OpenLocalLipschitzCompact
  LipschitzConstantSealed
  MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceLocalFlat
  SlicePropertiesImageMass SlicePropertiesFiniteVariation
  SlicePropertiesVariationSets NormalTopSlabForm NormalTopForms
  NormalTopStatement
  SubgraphHeightSliceMap SubgraphHeightSliceAmbientIntegral
  SubgraphSliceCompactNormal SubgraphSliceVariationPlateau
  SubgraphSliceVerticalCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphLocalHeightSliceVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R N setT).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation D0 := (@current_test_space R h2 N setT hU 0).
Local Notation hE0 := (@current_smooth_space_laws R h2 N setT hU 0).
Local Notation cv0 := (@current_test_value R h2 N setT hU 0).
Local Notation rep m :=
  (@is_integration_representable_current R h2 N m setT hU).
Local Notation var m := (@normal_top_variation R h2 n m).
Local Notation sliceMass m := (@CurrentMass.value R h2 N m setT hU).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation lflat m := (@is_locally_flat_current R h2 N m setT hU).
Local Notation local_slice P hP := (@map_slice_local R h2 N 1 k setT hU
  h hLocal P hP).
Local Notation slice P hP := (@map_slice R h2 N 1 k setT hU h hLocal P hP).
Local Notation cut m beta := (@current_contraction R h2 N 0 m setT hU
  (smooth_test_inclusion hE0 beta)).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation vertical P := (@current_contraction R h2 N 1 k setT hU alpha
  (@current_degree_transport R h2 N setT hU (k + 1) (1 + k) (addnC k 1) P)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).

(** Source for [subgraph_height_slice_variation_on_plateau]: the
    local version of the 4.3.2(2) calculation in Federer 4.5.9 (13),
    p. 489. For each Borel set in the plateau, apply 4.3.2(2) to
    the compact flat current and then remove its scalar cutoff on
    this set, for both the current and its slices. *)
Theorem subgraph_height_slice_variation_on_plateau (P : C (k + 1))
    (hP : lflat (k + 1) P) (beta : D0) (A : set UT) :
  @is_locally_normal_current R h2 N setT hU (k + 1) P ->
  rep k (vertical P) -> borel_set A ->
  (forall x, A x -> zero_form_value (cv0 beta (set_val x)) = 1) ->
  measure_almost_everywhere Leb [set y : YT | rep k (local_slice P hP y)] ->
  is_measure_integral Leb (partial_function_total
    (fun y : YT => var k (local_slice P hP y) A)) (var k (vertical P) A).
Proof.
move=> hNP hQ hA hPlateau hRepAE.
pose T := cut (k + 1)%N beta P.
pose hT := hP beta.
have [K [hTK [hFK hFin]]] := @subgraph_slice_compact_normal R h2 n
  (k + 1) P beta hNP.
have hTR : rep (k + 1)%N T := hTK.1.1.1.
have hL := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  setT h (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hLeast := LipschitzConstant.laws hL.
pose Q := @map_slice_form_contraction R h2 N 1 k setT hU h hLocal T hT
  (fun _ => @map_slice_volume_form R h2 1).
have eQ : Q = cut k beta (vertical P).
  rewrite /Q /T subgraph_height_flat_volume_contraction.
  rewrite subgraph_cutoff_degree_transport.
  exact: subgraph_vertical_cutoff_commute.
have hQR : rep k Q.
  rewrite eQ.
  exact: (@current_contraction_represented R h2 N 0 k setT hU
    (smooth_test_inclusion hE0 beta) (vertical P) hQ).
have hI := @slice_variation_borel_integral R h2 N 1 k setT hU h hLocal
  K _ hLeast T hTR hFK hFin hT hQR A hA.
rewrite -(normal_top_variation_represented hQR) eQ in hI.
rewrite (subgraph_slice_variation_plateau hQ hA hPlateau) in hI.
pose hm := euclidean_lebesgue_is_measure R 1.
have hLocalAE := @federer_4_3_1_slice_locally_flat R h2 N 1 k setT hU
  h hLocal P hP.
have hFiniteAE := @slice_mass_image_density R h2 N 1 k setT hU h hLocal
  K _ hLeast T hTR hFK hFin hT hQR.
apply: (measure_integral_almost_equal hm hI).
have hAE := measure_almost_everywhere_and hm hRepAE
  (measure_almost_everywhere_and hm hLocalAE hFiniteAE).
apply: (measure_almost_everywhere_mono hm _ hAE) => y.
move=> [hR [hS [t [_ [_ [hSlice hMass]]]]]].
have eS : slice T hT y = cut k beta (local_slice P hP y).
  exact: (map_slice_at_unique hSlice (hS.1 beta)).
have hFinS : (sliceMass k (slice T hT y) < +oo)%E := le_lt_trans hMass (ltry _).
have hCut : rep k (slice T hT y).
  rewrite eS.
  exact: (@current_contraction_represented R h2 N 0 k setT hU
    (smooth_test_inclusion hE0 beta) (local_slice P hP y) hR).
exists (var k (local_slice P hP y) A); split; last by [].
change (@slice_finite_variation R h2 N setT hU k (slice T hT y) A =
  var k (local_slice P hP y) A).
rewrite (slice_finite_variation_value hCut A hFinS).
rewrite -(normal_top_variation_represented hCut) eS.
exact: (subgraph_slice_variation_plateau hR hA hPlateau).
Qed.

End SubgraphLocalHeightSliceVariation.
