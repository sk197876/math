(** Kolasiński, Lemmas 9.13 and 9.17. The range of the
    comparison graph differential gives a continuous
    tangent projector field and a bounded tilt integrand. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology normedtype num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology FiniteCoordinates EuclideanRectangularAdjoint OrthogonalMaps
  EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology HomInner FiniteNormContinuity RealMetricBackground
  NormMetricScaleContinuity RealNormUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors AllardProjectionDifferenceNorm
  AllardProjectionGapDecomposition AllardImageVarifoldMaps.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame GraphTiltProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTiltField.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H d e := (Hom (E d) (E e)).
Local Notation HP d e := (@euclidean_hom_inner_productP R d e).
Local Notation W d e := (inner_metric_space (HP d e)).
Local Notation AP := (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n)).
Local Notation Y := (inner_metric_space AP).
Local Notation onorm d e := (@euclidean_operator_norm R d e).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation proj S := (set_val (S : GA) : H n n).
Variables (T : GA) (p : H n m) (q : H n l).
Local Notation pmap := (fun z : X n => (p z : X m)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph D := (j+hom_comp i D).
Local Notation Id := (hom_of_linear (linear_id (E n))).
Variables (Dv : X m -> W m l).
Local Notation tilt P := (fun z : GB => onorm n n (proj z.2-proj (P (p z.1)))).

Theorem mk2_9_17_comparison_tilt_field :
  mk2_8_2_projections T p q -> continuous Dv ->
  exists P : X m -> GA,
    (forall x z, proj (P x) z=z <-> range (graph (Dv x)) z) /\
    continuous (tilt P : GB -> R^o) /\
    (forall z, 0 <= tilt P z <= 1).
Proof.
move=> frame cont_Dv.
have [_ [orth_i [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have p_contract z : N m (p z) <= N n z :=
  (@menne_projection_contract R m l T p q (mk2_8_2_projections_menne frame) z).1.
have cancel_p F : cancel (graph F) p.
  by move=> x; rewrite hom_addE hom_compE (linD (hom_linear p)) pj pi0 addr0.
have projections F : exists P : GA, forall z, proj P z=z <-> range (graph F) z.
  have [S [orthogonal fixed]] := @mk2_injective_range_projector R n m (graph F) (can_inj (cancel_p F)).
  by exists (projection_grassmann_of orthogonal).
have [P fixed] := choice projections.
have same_norm Z : inner_norm AP Z = inner_norm (HP n n) Z.
  by rewrite euclidean_hilbert_hom_normE.
have q_cont : continuous (fun F : W m l => (proj (P F) : Y)).
  apply: (@metric_fixed_lipschitz_continuous R (W m l) Y _ (Num.sqrt (n%:R:R)) (sqrtr_ge0 _)).
  move=> F G; rewrite !inner_metric_distanceE same_norm.
  have gap := @mk2_5_5_graph_projection_gap R n m p (graph F) (graph G) (proj (P F)) (proj (P G))
    (cancel_p F) p_contract (projection_grassmannP (P F)) (projection_grassmannP (P G)) (fixed F) (fixed G).
  have diff_le : onorm m n (graph F-graph G) <= onorm m l (F-G).
    apply: (@hom_operator_norm_least R (E m) (E n) _ _ (IP m) (IP n) m _ (@coordinate_basisP R m)).
    - exact: hom_operator_norm_nonnegative.
    move=> v.
    rewrite (linB (hom_eval_linear v)) !hom_addE !hom_compE.
    have cancel_j : j v+i (F v)-(j v+i (G v)) = i (F v)-i (G v).
      by rewrite opprD addrACA subrr add0r.
    rewrite cancel_j -(linB (hom_linear i)) (orthogonal_map_norm (IP l) (IP n) orth_i) -(linB (hom_eval_linear v)).
    exact: hom_operator_norm_bound.
  apply: le_trans (euclidean_hilbert_le_dimension_operator_norm _) _.
  have size := le_trans gap (le_trans diff_le (euclidean_operator_le_hilbert_norm (F-G))).
  exact: (@ler_wpM2l R (Num.sqrt (n%:R:R)) (sqrtr_ge0 _) _ _ size).
have p_cont : continuous pmap.
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01)=> x y.
  by rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)); exact: p_contract.
pose field (z : X n) := (proj (P (Dv (p z))) : Y).
have cont_field : continuous field.
  move=> z.
  have local_Dv := continuous_comp (p_cont z) (cont_Dv (p z)).
  exact: continuous_comp local_Dv (q_cont (Dv (p z))).
have cont_plane : continuous (fun z : GB => (proj z.2 : Y)).
  move=> z; exact: (continuous_comp (@grassmann_bundle_plane_continuous R n m z)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R n m) z.2)).
have cont_difference : continuous (fun z : GB => (proj z.2-field z.1 : Y)).
  move=> z; apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]); first exact: cont_plane z.
  exact: (continuous_comp (@grassmann_bundle_point_continuous R n m z) (cont_field z.1)).
have cont_norm : continuous (fun F : Y => (onorm n n F : R^o)).
  apply: (@seminorm_inner_bound_continuous R (H n n) _ AP (onorm n n)
    (euclidean_operator_norm_is_norm R n n).1 1 ler01)=> F.
  by rewrite mul1r same_norm; exact: euclidean_operator_le_hilbert_norm.
exists (fun x => P (Dv x)); split; first by move=> x; exact: fixed.
split.
  move=> z; exact: continuous_comp (cont_difference z) (cont_norm (proj z.2-field z.1)).
move=> z; apply/andP; split; first exact: hom_operator_norm_nonnegative.
have S := projection_grassmannP z.2.
have P' := projection_grassmannP (P (Dv (p z.1))).
have [gap _ _ _ _] := allard_8_9_3 S P'.
rewrite gap.
apply: (@hom_operator_norm_least R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n)); first exact ler01.
move=> v; rewrite hom_compE mul1r.
have left := @allard_projector_nonexpansion R n (proj z.2)
  (orthogonal_projector_idempotent S) (orthogonal_projector_symmetric S).
have right := @allard_projector_nonexpansion R n (proj (P (Dv (p z.1))))
  (orthogonal_projector_idempotent P') (orthogonal_projector_symmetric P').
exact: le_trans (left _).2 (right v).1.
Qed.

End DecayComparisonTiltField.
