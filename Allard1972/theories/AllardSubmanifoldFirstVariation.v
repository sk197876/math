(** Allard (1972), 3.5 and 4.2(1), pp. 431 and 434.
    For the varifold of a smooth submanifold, integrate the
    projected divergence using its ordinary tangent projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness FiniteCoordinates EuclideanSubmanifoldUP
  TangentConeUP SubmanifoldApproximateTangent MeasureApproximateTangentUP RectifiableSetUP HausdorffMeasure HomInner
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureSubsetIntegral RestrictedIntegralIdentity
  CompactSupportFunctionUP RealMetricBackground BorelFunctionUP BorelFunctionBasic
  SummableRealFunctionUP PartialFunctionUP.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmann AllardVarifolds
  AllardSetVarifold AllardRectifiableVarifolds AllardFirstVariation AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSubmanifoldFirstVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation B := (@coordinate_basisP R n).
Local Notation T := (Hom E E).
Local Notation H := (@hausdorff_measure R X k).
Variables (M : set X) (S : E -> T).
Local Notation mu := (measure_restrict H M).
Local Notation V := (@set_varifold R n k M).

Theorem allard_submanifold_first_variation_integral (g : E -> E) (D : E -> T) :
  (k <= n)%N -> @is_euclidean_submanifold R n k 1 M ->
  @is_locally_rectifiable_set R n k M -> is_measure_m_rectifiable H k M -> measure_measurable H M ->
  (forall z, M z -> is_orthogonal_projector P B k (S z) /\
    forall v, (exists u, S z u = v) <-> norm_tangent_cone N M z v) ->
  is_first_variation_test_field setT g D ->
  is_measure_subset_integral H M (real_total_integrand (fun z => hom_inner P P B (D z) (S z)))
    (first_variation V D)%:E.
Proof.
move=> dimension manifold locally_rect rectifiable measurable projector test.
have is_H := @hausdorff_measure_is_measure R X k.
have is_mu := measure_restrict_is_measure is_H M.
have is_V := set_varifold_is_varifold locally_rect.
have divergence := first_variation_integral is_V test.
pose F := @simplified_first_variation_integrand R n k D.
have F_borel : is_borel_function (F : grassmann_bundle R n k -> real_line_metric R).
  exact: continuous_borel_function (@first_variation_integrand_K R n k g D test).1.
have actual := (@set_varifold_integral R n k M F dimension locally_rect F_borel _).1 divergence.
have tangent := @submanifold_approximate_tangent_almost R n k 1 M isT manifold rectifiable measurable.
change (measure_almost_everywhere mu [set z | measure_approximate_tangent_cone
  (inner_norm_real_norm P) mu k z = norm_tangent_cone N M z]) in tangent.
have in_M : measure_almost_everywhere mu M.
  by rewrite /measure_almost_everywhere /mu /measure_restrict setICr (measure_empty is_H).
pose f := real_total_integrand (fun z : X => hom_inner P P B (D z) (S z)).
have same : measure_almost_equal mu (set_tangent_integrand M F) f.
  apply: (measure_almost_everywhere_mono is_mu _ (measure_almost_everywhere_and is_mu in_M tangent)).
  move=> z [Mz tangent_z].
  have [is_S range_S] := projector z Mz.
  pose Sz := projection_grassmann_of is_S.
  have tangent_S : partial_function_graph (@approximate_tangent_plane R n k mu) z Sz.
    change (measure_approximate_tangent_cone (inner_norm_real_norm P) mu k z =
      norm_tangent_cone N M z) in tangent_z.
    apply/approximate_tangent_planeE; rewrite tangent_z.
    by apply/seteqP; split=> v; [exact: (range_S v).2 | exact: (range_S v).1].
  exists (F (z,Sz))%:E; split.
  - by exists Sz.
  - by rewrite /f real_total_integrand_graph.
have equality := measure_integral_almost_equal is_mu actual same.
exact: (@restricted_integral_zero_extension_iff R X H is_H M f _ measurable).1 equality.
Qed.

End AllardSubmanifoldFirstVariation.
