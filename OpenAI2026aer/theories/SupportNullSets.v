(** OpenAI (2026), Theorem 1.1, the final comparison of Hausdorff measure
    with varifold weight. Federer 2.10.19(3) supplies the comparison on
    open sets. Compact restrictions make the weight Radon on the
    ambient Euclidean space and preserve the density in their interiors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  HausdorffMeasure HausdorffSphericalComparison SphericalMetricDensityTheorems
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostBasic MeasureSupport
  RadonMeasureUP MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import StationaryDensity RegularityStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportNullSets.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

(** Source for [aer_support_weight_null_hausdorff_null]: the last
    paragraph of the proof of OpenAI (2026), Theorem 1.1. *)
Lemma aer_support_weight_null_hausdorff_null (A : set X) :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  A `<=` U `&` measure_support weight -> weight A = 0%E -> H A = 0%E.
Proof.
move=> open_U integral_V stationary support_A null_A.
have is_V := integral_V.1.
have measure_weight := local_varifold_weight_is_measure is_V.
have [K [O [compact_K open_O _ covering]]] := open_set_compact_exhaustion open_U.
pose D j := A `&` O j.
have measure_H := @hausdorff_measure_is_measure R X m.
have sub_union : A `<=` \bigcup_j D j.
  move=> x Ax; have [j _ Ox] := covering x (support_A x Ax).1.
  by exists j.
apply: (measure_null_subset measure_H sub_union).
apply: (measure_null_countable_union measure_H (countableP [set: nat]))=> j _.
have [compact_j K_U] := compact_K j.
have [open_j O_K] := open_O j.
pose nu := varifold_weight (allard_local_base_cut V (K j)).
have [measure_nu radon_nu] := allard_3_1 (allard_local_base_cut_varifold is_V compact_j K_U).
have agree B : B `<=` O j -> nu B = weight B.
  by move=> B_O; exact: local_varifold_weight_base_cut (subset_trans B_O O_K).
have null_D : nu (D j) = 0%E.
  rewrite agree; first exact: (measure_null_subset measure_weight (@subIsetl X A (O j)) null_A).
  exact: subIsetr.
have density_bound x : D j x -> ((1 / 2 : R)%:E < upper_metric_density m nu x)%E.
  move=> [Ax Ox].
  have [Ux support_x] := support_A x Ax.
  have [e e0 near_U] := (metricType_numDomainType.nbhs_mdistP x U).1
    (open_nbhs_nbhs (conj open_U Ux)).
  have e20 : 0 < e / 2 by rewrite divr_gt0.
  have e2e : e / 2 < e by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
  have small : metric_closed_ball x (e / 2) `<=` U.
    by move=> y hy; exact: near_U y (le_lt_trans hy e2e).
  have [c [density _ _]] := aer_2_1_density_closed_balls open_U integral_V stationary e20 small.
  have c1 := aer_2_1_support_density open_U integral_V stationary Ux support_x density.
  have at_c := (allard_density_local_agreement m open_j Ox agree c%:E).2 density.
  have [upper _] := (metric_density_graph _ _ _ _).1 at_c.
  rewrite upper lte_fin; apply: lt_le_trans _ c1.
  by rewrite ltr_pdivrMr // mul1r ltr1n.
have closed_measurable B : closed B -> measure_measurable nu B.
  by move=> closed_B; rewrite -(setCK B); exact: measure_measurable_complement
    (radon_open_measurable radon_nu (closed_openC closed_B)).
have bound : (((1 / 2 : R)%:E) * spherical_measure m (D j) <= nu (D j))%E.
  apply: (radon_outer_greatest radon_nu)=> W open_W D_W.
  exact: (@federer_2_10_19_3 R X m nu (D j) W (1 / 2)
    measure_nu closed_measurable open_W D_W density_bound).
pose S := spherical_measure m (D j).
have nonneg_S : (0 <= S)%E :=
  measure_nonnegative (@spherical_measure_is_measure R X m) _.
have zero_S : S = 0%E.
  apply/eqP; rewrite eq_le nonneg_S andbT leNgt; apply/negP=> positive_S.
  have coefficient : (0 < ((1 / 2 : R)%:E))%E by rewrite lte_fin divr_gt0.
  have positive_product := mule_gt0 coefficient positive_S.
  by move: bound; rewrite null_D leNgt positive_product.
apply/eqP; rewrite eq_le (measure_nonnegative measure_H) andbT.
by rewrite -zero_S; exact: hausdorff_measure_le_spherical_measure.
Qed.

(** Source for [aer_singular_hausdorff_null_of_weight_null]: the last
    inference in the proof of OpenAI (2026), Theorem 1.1. *)
Lemma aer_singular_hausdorff_null_of_weight_null :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  weight (@aer_singular_points R n m U V) = 0%E ->
  H (@aer_singular_points R n m U V) = 0%E.
Proof.
move=> open_U integral_V stationary.
apply: (aer_support_weight_null_hausdorff_null open_U integral_V stationary).
exact: subDsetl.
Qed.
End SupportNullSets.
