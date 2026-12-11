(** Federer (1969), 4.1.28(3), p. 385: the original
    compact Euclidean source is Lebesgue measurable,
    bounded and of finite measure. These earlier
    compact-set facts also support the compact-subset
    example in 4.1.29, p. 386. No nonempty
    or positive-measure compact set is selected. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet EuclideanClosedSupportTubeNorm
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  MeasureUP RadonBorelRegularity RadonMeasureUP
  CoveringFamilyUP CompactSetDistanceProfile CompactMetricBounded
  MetricBoundedClosureLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanCompactData.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation IT := (inner_metric_space hB).
Variable U : set X.
Variable K : smooth_compact_set hN U.

(** Source for [euclidean_smooth_compact_lebesgue_measurable]:
    the compact K used in the final example of 4.1.29,
    p. 386, has the preceding Lebesgue-measurability law.
    The two existing presentations of its Euclidean topology
    agree, including ambient dimension zero. *)
Theorem euclidean_smooth_compact_lebesgue_measurable :
  measure_measurable (@euclidean_lebesgue_measure R m)
    (smooth_compact_carrier K).
Proof.
have hCompact : @compact IT (smooth_compact_carrier K).
  exact: (@inner_norm_compact_topology_iff R X B hB
    (smooth_compact_carrier K)).2 (smooth_compact_is_compact K).
exact: (@radon_compact_measurable R IT
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_radon R m) (smooth_compact_carrier K) hCompact).
Qed.

(** Source for [euclidean_smooth_compact_lebesgue_finite]:
    K has finite Lebesgue measure in the compact-subset
    example, 4.1.29, p. 386. This is the original
    compact-finiteness conclusion, with no normal-current premise. *)
Theorem euclidean_smooth_compact_lebesgue_finite :
  ((@euclidean_lebesgue_measure R m) (smooth_compact_carrier K) < +oo)%E.
Proof.
apply: (@radon_compact_finite R IT (@euclidean_lebesgue_measure R m)
  (euclidean_lebesgue_radon R m) (smooth_compact_carrier K)).
exact: (@inner_norm_compact_topology_iff R X B hB
  (smooth_compact_carrier K)).2 (smooth_compact_is_compact K).
Qed.

(** Source for [euclidean_smooth_compact_bounded]: the
    compact parametrizing set K in 4.1.29, p. 386,
    is bounded for the preceding characteristic-current
    construction. The empty compact set is handled separately,
    without applying a nonempty compact-set choice. *)
Theorem euclidean_smooth_compact_bounded :
  @metric_set_bounded R IT (smooth_compact_carrier K).
Proof.
case: (pselect (smooth_compact_carrier K !=set0))=> [hNonempty|hEmpty].
- have hCompact : @compact IT (smooth_compact_carrier K).
    exact: (@inner_norm_compact_topology_iff R X B hB
      (smooth_compact_carrier K)).2 (smooth_compact_is_compact K).
  pose C : compact_metric_set IT :=
    exist _ (smooth_compact_carrier K) (mem_set (conj hCompact hNonempty)).
  exact: (@compact_metric_diameter_finite R IT C).
- have hZero : smooth_compact_carrier K = set0.
    apply: funext=> x; apply: propext; split; last by move=> [].
    move=> hx; exfalso; apply: hEmpty; exists x; exact: hx.
  rewrite hZero; exact: (@metric_bounded_empty R IT).
Qed.
End EuclideanCompactData.
