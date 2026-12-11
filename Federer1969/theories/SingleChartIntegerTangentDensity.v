(** Federer (1969), 4.1.28, pp. 385–386:
    condition (3) implies condition (4)
    by the original successive residual charts
    and their L1 sum. The summands
    have integer multiplicity by 4.1.25;
    the carrier union and common tangents
    use 2.10.19(4) and 3.2.19.
    The published erratum's cancellation locus
    and j>1 mass bound are retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry RectifiableCurrentCharacterisationUP
  SingleChartRapidIntegerDensitySeries IntegerTangentDensitySeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [single_chart_integer_tangent_density]: the
    complete original positive-degree implication (3)
    to (4) in 4.1.28, pp. 385–386.
    Only the printed standing compact-support
    hypothesis and the original unsigned-chart
    mass approximation are assumed. The original
    all-test action, positive integer length
    and actual carrier tangent are conclusions. *)
Theorem single_chart_integer_tangent_density (R : realType)
    (h2 : (1+1 : R) != 0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  (0<m)%N ->
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU m T) ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T ->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
move=> hM hCompact hApprox.
have [u [a [_ [hEach [hA [hFinite [hBound [hLimit _]]]]]]]] :=
  @single_chart_rapid_integer_density_series R h2 n m U hU T hM hCompact hApprox.
exact: (@majorised_integer_tangent_density_series R h2 n m U hU
  u a T hM hCompact hEach hA hFinite hBound hLimit).
Qed.
