(** Federer (1969), 4.2.28, p. 434. The part of a locally
    flat current supported on lower-dimensional strata
    vanishes by the null-support theorem of 4.1.21. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness SmoothCompactSet SmoothTestSpaces CurrentSpaces
  CurrentSupportGeometry CurrentSupportAgreement CurrentEvaluation
  CurrentContraction CurrentContractionSupport CurrentTestContractionSupport
  CurrentScalarPlateau CurrentNeighbourhoodCutoff FlatCurrentsUP
  HausdorffMeasure IntegralGeometricMeasure MeasureAlmostBasic
  GeometricHausdorffNullComparison CurrentFlatIntegralGeometricNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [analytic_chain_local_support_hausdorff_null]:
    the null remainder in Federer 4.2.28, p. 434 uses 4.1.21
    on compact scalar localizations. This retains the local
    flat hypothesis in the original modular-free sense. *)
Theorem analytic_chain_local_support_hausdorff_null (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) (A Z : set (R_n R n)) :
  (0 < m <= n)%N -> @is_locally_flat_current R h2 n m U hU T ->
  @open (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n))) A -> A `<=` U ->
  @current_support R h2 n U hU m T `&` A `<=` Z ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n))
    m Z = 0%E ->
  @current_support R h2 n U hU m T `<=` U `\` A.
Proof.
move=> /andP [hm hmn] hT hA hAU hZ hNull x hx; split; first exact hx.1.
move=> hxA.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose K := @smooth_compact_singleton R X NX hNX U x (hAU x hxA).
have hKA : smooth_compact_carrier K `<=` A by move=> y ->.
have [gamma [hGamma [V [hV [hKV [hVA hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n U hU K A hA hKA hAU.
pose g := smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N)
  gamma.
pose Q := @current_contraction R h2 n 0%N m U hU g T.
have hFlat : @is_flat_current R h2 n m U hU Q := hT gamma.
have hQZ : @current_support R h2 n U hU m Q `<=` Z.
  move=> y hy.
  have hyT := @current_contraction_support_subset R h2 n 0%N m U hU g T y hy.
  have hyG := @current_contraction_test_support_subset R h2 n 0%N m U hU
    gamma T y hy.
  exact (@hZ y (conj hyT (@hGamma y hyG))).
have hIG := @integral_geometric_hausdorff_null R n m hmn 1%E Z (lexx _) hNull.
have hQIG := measure_null_subset
  (@integral_geometric_measure_is_measure R n m hmn 1%E (lexx _)) hQZ hIG.
have hZero := @current_flat_integral_geometric_null R h2 n m hmn U hU Q
  hm hFlat hQIG.
have hAgree (psi : @current_test_space R h2 n U hU m) :
    @current_test_support R h2 n m U hU psi `<=` V ->
    @current_value R h2 n U hU m T psi = @current_value R h2 n U hU m Q psi.
  move=> hPsi; rewrite current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau
    R h2 n m U hU V g hOne psi hPsi).
have hDiff := @current_support_difference_agreement R h2 n m U hU T Q V
  hV hAgree.
rewrite hZero subr0 in hDiff.
exact: (hDiff x hx).2 (hKV x (erefl x)).
Qed.
