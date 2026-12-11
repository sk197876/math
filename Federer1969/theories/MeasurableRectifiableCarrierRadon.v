(** Federer (1969), 4.1.28(4), p. 385:
    the original measurable rectifiable carrier
    gives an actual Radon Hausdorff restriction.
    Reuse the finite-measure clause already
    included in (H^m,m)-rectifiability, 3.2.14(4),
    p. 252, and the proved finite
    Borel restriction and Euclidean Radon results.
    No density argument or ambient Hausdorff
    local-finiteness hypothesis is needed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureRestriction RectifiableSetUP HausdorffMeasure
  HausdorffClosedCoverAgreement BorelRegularMeasureUP BorelRegularFiniteRestriction
  RadonMeasureUP StructureEuclideanFiniteRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [measurable_rectifiable_carrier_radon]:
    the actual Radon carrier measure used
    for (4) to (5) in 4.1.28,
    p. 385. Its finite mass is
    the original rectifiability clause, not
    a new analytic assumption. *)
Theorem measurable_rectifiable_carrier_radon (R : realType) n m
    (B : set (R_n R n)) :
  let XT := inner_metric_space (@euclidean_inner_productP R n) in
  let H := @hausdorff_measure R XT m in
  measure_measurable H B ->
  @is_measure_m_rectifiable R XT H m B ->
  @is_radon_measure R XT (measure_restrict H B).
Proof.
move=> XT H hB hRect.
have hH := @hausdorff_measure_is_measure R XT m.
apply: (@structure_euclidean_finite_borel_radon R n (measure_restrict H B)).
- exact: measure_restrict_is_measure hH B.
- exact: (@borel_regular_finite_measurable_restriction R XT H hH
    (@hausdorff_measure_borel_regular R XT m) B hB hRect.2).
- by rewrite /measure_restrict setIT; exact: hRect.2.
Qed.
