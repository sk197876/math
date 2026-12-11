(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): use
    the density-one theorem 3.2.19 on
    the original measurable Hausdorff carrier.
    Its original finite-measure rectifiability
    clause supplies finiteness. The norm
    metric of currents has the same
    balls and Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerOwnNormTopology
  HausdorffMeasure HausdorffSphericalComparison RectifiableSetUP RectifiableDensityTangent
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP RadonBorelRegularity PartialFunctionUP MetricDensities
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [rectifiable_carrier_metric_data]:
    the original finite Hausdorff carrier,
    its actual density one and the
    spherical domination used in the
    proof of 4.1.28, p. 386.
    No finite measure of the ambient
    open domain is assumed or needed. *)
Theorem rectifiable_carrier_metric_data (R : realType) n m (B : set (R_n R n)) :
  let IT := inner_metric_space (@euclidean_inner_productP R n) in
  let NT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R IT m in
  let gamma := measure_restrict H B in
  measure_measurable H B -> @is_measure_m_rectifiable R IT H m B ->
  is_measure gamma /\ @is_borel_regular_measure R NT gamma /\ gamma setT < +oo /\
  (forall A, gamma A <= @spherical_measure R NT m A) /\
  measure_almost_everywhere gamma [set x |
    partial_function_graph (@metric_density R NT m gamma) x 1].
Proof.
move=> IT NT H gamma hB hRect.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := measure_restrict_is_measure hH B.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
split; first exact hGamma.
split; first exact (@radon_borel_regular R NT gamma hGamma hNormRadon).
split; first by rewrite /gamma /measure_restrict setIT; exact: hRect.2.
split.
- move=> A.
  have hSubset : gamma A <= H A.
    exact (@measure_mono R IT H hH (B `&` A) A (fun x hx => hx.2)).
  apply: le_trans hSubset _.
  change (is_true (@hausdorff_measure R IT m A <= @spherical_measure R NT m A)%E).
  rewrite -(@inner_own_norm_hausdorff R (R_n R n) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m A).
  exact: @hausdorff_measure_le_spherical_measure R NT m A.
- have hOriginal := (@federer_3_2_19 R m n B hRect hB).1.
  pose Good := [set x | partial_function_graph (@metric_density R NT m gamma) x 1].
  change (H (B `\` Good) = 0).
  apply: (measure_null_subset hH _ hOriginal) => x [hX hNot]; split=> //.
  move=> [hDensity _]; apply: hNot.
  change (partial_function_graph (@metric_density R IT m gamma) x 1).
  exact hDensity.
Qed.
