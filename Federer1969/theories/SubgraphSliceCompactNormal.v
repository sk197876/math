(** Federer (1969), 4.5.9 (13), p. 489. For the use of 4.3.2(2),
    cutting off the locally normal subgraph boundary gives a flat
    current of finite mass in a single compact support class. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentContraction CurrentContractionCompactSupport
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  LocallyNormalScalarContraction
  FlatCurrentFinite CompactRepresentedCurrentMass
  NormalTopSlabForm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSliceCompactNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 (n + 1) setT hU m).
Local Notation D0 := (@current_test_space R h2 (n + 1) setT hU 0).
Local Notation normX := (inner_norm_real_norm
  (@euclidean_inner_productP R (n + 1))).
Local Notation hE := (@current_smooth_space_laws R h2 (n + 1) setT hU 0).
Local Notation cut beta := (@current_contraction R h2 (n + 1) 0 m setT hU
  (smooth_test_inclusion hE beta)).

(** Source for [subgraph_slice_compact_normal]: the compact scalar
    cutoff in the proof of Federer 4.5.9 (13), p. 489, gives a
    normal current by 4.1.7 and hence a compact flat current of
    finite mass by 4.1.12. *)
Lemma subgraph_slice_compact_normal (P : C) (beta : D0) :
  @is_locally_normal_current R h2 (n + 1) setT hU m P ->
  exists K : smooth_compact_set normX setT,
    @normal_currents_supported_in R h2 (n + 1) setT hU m K (cut beta P) /\
    @is_flat_current_supported_in R h2 (n + 1) m setT hU K (cut beta P) /\
    (@CurrentMass.value R h2 (n + 1) m setT hU (cut beta P) < +oo)%E.
Proof.
move=> hP.
have [K hK] := smooth_test_support_bound hE beta.
have hFiniteNormal := @locally_normal_compact_scalar_contraction R h2
  (n + 1) setT hU m beta P hP.
have hSupport := @current_contraction_support_compact_bound R h2
  (n + 1) 0 m setT hU K (smooth_test_inclusion hE beta) P hK.
have hNormal : @normal_currents_supported_in R h2 (n + 1) setT hU m
    K (cut beta P) by split; [exact: hFiniteNormal | exact: hSupport].
exists K; split; first exact: hNormal.
split; first exact: supported_normal_current_is_flat hNormal.
exact: (@compact_represented_current_finite_mass R h2 (n + 1) m setT hU
  (cut beta P) hFiniteNormal.1.1
  (@current_contraction_by_test_compact R h2 (n + 1) 0 m setT hU beta P)).
Qed.

End SubgraphSliceCompactNormal.
