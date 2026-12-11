(** Federer (1969), 4.5.9 (12), p. 489. For every locally normal
    current the local height slices are representable by integration
    for almost every height, by the compact normal slice theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP
  MeasureAlmostBasic SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactExhaustionUP
  SmoothCompactExhaustionExistence CurrentSpaces CurrentIntegrationCriterion
  CurrentLocalRepresentation CurrentRepresentableSmoothProducts
  CurrentSupportGeometry CurrentContraction CurrentScalarCutoffs
  AlternatingZero FlatCurrentsUP NormalCurrentsUP MapSliceDefinition
  MapSliceSliceLaws MapSliceLocalFlat SlicePropertiesNormal
  OpenLocalLipschitzCompact LipschitzConstantSealed NormalTopSlabForm
  SubgraphHeightSliceMap SubgraphSliceCompactNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightSliceRepresentable.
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
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation D0 := (@current_test_space R h2 N setT hU 0).
Local Notation tv0 := (@current_test_value R h2 N setT hU 0).
Local Notation hE0 := (@current_smooth_space_laws R h2 N setT hU 0).
Local Notation rep m :=
  (@is_integration_representable_current R h2 N m setT hU).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation lflat m := (@is_locally_flat_current R h2 N m setT hU).
Local Notation lslice P hP :=
  (@map_slice_local R h2 N 1 k setT hU h hLocal P hP).
Local Notation slice P hP := (@map_slice R h2 N 1 k setT hU h hLocal P hP).
Local Notation cut m beta := (@current_contraction R h2 N 0 m setT hU
  (smooth_test_inclusion hE0 beta)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).

Variables (P : C (k + 1)) (hP : lflat (k + 1) P).
Hypothesis hNP : @is_locally_normal_current R h2 N setT hU (k + 1) P.

(** Source for [subgraph_height_cutoff_slice_normal]: applying
    Federer 4.3.2(3), p. 438, on the compact cutoff gives normal
    height slices in the argument of 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_cutoff_slice_normal (beta : D0) :
  measure_almost_everywhere Leb [set y : Y |
    @is_normal_current R h2 N setT hU k
      (slice (cut (k + 1)%N beta P) (hP beta) y)].
Proof.
have [K [hK _]] := @subgraph_slice_compact_normal R h2 n (k + 1)
  P beta hNP.
have hLip := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  setT h (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hN := @federer_4_3_2_3 R h2 N 1 setT hU h hLocal K _
  (LipschitzConstant.laws hLip) k _ (hP beta) hK.
apply: (measure_almost_everywhere_mono hLeb _ hN)=> y [_ [hy _]].
exact: hy.
Qed.

(** Source for [subgraph_local_height_slice_representable]: the
    compact scalar localization in Federer 4.3.1, p. 437, preserves
    representability on a countable exhaustion, as required for
    Federer 4.5.9(12) and (13), p. 489. *)
Lemma subgraph_local_height_slice_representable :
  measure_almost_everywhere Leb [set y : Y | rep k (lslice P hP y)].
Proof.
have [K hK] := @smooth_compact_exhaustion_exists R X NX hNX N
  (@coordinate_basis R N) (@coordinate_basisP R N) setT hU.
have hCut i : exists gW : D0 * set X,
    smooth_compact_carrier (K i) `<=` gW.2 /\
    forall x, gW.2 x -> tv0 gW.1 x = @zero_form R X R^o 1.
  have [gamma [W [_ [hKW [_ hOne]]]]] :=
    @current_compact_scalar_cutoff R h2 N setT hU (K i).
  by exists (gamma, W).
have [g hg] := choice hCut.
have hAll := measure_almost_everywhere_countable hLeb (countableP _)
  (fun i (_ : [set: nat] i) => subgraph_height_cutoff_slice_normal (g i).1).
have hLocalSlice := @federer_4_3_1_slice_locally_flat R h2 N 1 k
  setT hU h hLocal P hP.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAll hLocalSlice))=> y [hN [hL _]].
apply: current_compact_scalar_representation=> delta.
have [J hJ] := smooth_test_support_bound hE0 delta.
have [i [V [_ [hJV hVK]]]] := smooth_compact_exhaustion_neighbourhood hK J.
have hSub : @current_test_support R h2 N 0 setT hU delta `<=` (g i).2.
  exact: subset_trans hJ (subset_trans hJV (subset_trans hVK (hg i).1)).
have hEq := @map_slice_at_eq R h2 N 1 k setT hU h hLocal
  _ _ y _ (hL (g i).1).
rewrite -(@map_slice_cutoff_contraction R h2 N setT hU k (g i).1 delta
  (g i).2 (lslice P hP y) (hg i).2 hSub) -hEq.
apply: current_contraction_represented.
exact: (hN i I).1.1.
Qed.
End SubgraphHeightSliceRepresentable.
