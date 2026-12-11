(** Federer (1969), 4.1.28(4)–(5), p. 385:
    the original measurable rectifiable carrier
    gives the Radon base on U required
    by the preceding current-density variation formula.
    Its finite measure is already part of
    3.2.14(4), p. 252. No whole-space
    Hausdorff local finiteness is asserted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  MeasureUP MeasureRestriction RectifiableSetUP HausdorffMeasure
  RadonMeasureUP RadonBorelRegularity OpenSubspaceMeasure
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation CurrentFiniteBorelTraceRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_tangent_carrier_trace_radon]:
    the actual carrier measure in the implication
    (4) to (5) of 4.1.28, p. 385.
    The measure is its literal relative trace
    on U; openness, empty U and degree
    zero keep their original meanings. *)
Theorem rectifiable_tangent_carrier_trace_radon (R : realType) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n)) :
  let IT := inner_metric_space (@euclidean_inner_productP R n) in
  let H := @hausdorff_measure R IT m in
  measure_measurable H B ->
  @is_measure_m_rectifiable R IT H m B ->
  @is_radon_measure R (current_domain R n U)
    (@open_subspace_measure R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U (measure_restrict H B)).
Proof.
move=> IT H hB hRect.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := measure_restrict_is_measure hH B.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n
  (measure_restrict H B) hGamma hRadon.
pose NT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
have hRegular := @radon_borel_regular R NT (measure_restrict H B) hGamma hNormRadon.
apply: (@current_finite_borel_trace_radon R n U hU (measure_restrict H B) hGamma hRegular).
by rewrite /measure_restrict setIT; exact: hRect.2.
Qed.
