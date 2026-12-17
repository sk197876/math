(** Federer (1969), 4.3.11, p. 448: the integral flat gauge from 4.1.24,
    p. 382, applied to the differences of almost-everywhere slices. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentFlatNorm
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison IntegralFlatSizeNegate IntegralFlatCurrentMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralGauge.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 N U hU k).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).

(** Source for [slice_integral_gauge]: the integral flat infimum of
    4.1.24, p. 382, in the estimate of 4.3.11, p. 448. The integrand
    is extended by zero off the almost-everywhere integral-flat domain. *)
Definition slice_integral_gauge (T : C) : \bar R :=
  if pselect (IFlat T) is left hT
  then (@IntegralFlatSize.value R h2 N k U hU K T hT)%:E else 0%E.

(** Source for [slice_integral_gauge_value]: supporting step for the integral
    flat size in Federer 4.1.24, pp. 381–382, used in the replacement of the
    compact flat norm in 4.3.11, p. 448. *)
Lemma slice_integral_gauge_value (T : C) (hT : IFlat T) :
  slice_integral_gauge T = (@IntegralFlatSize.value R h2 N k U hU K T hT)%:E.
Proof.
rewrite /slice_integral_gauge; case: pselect=> h; first by rewrite (Prop_irrelevance h hT).
by exfalso; exact: h.
Qed.

(** Source for [slice_integral_gauge_nonnegative]: supporting step for the
    integral flat size in Federer 4.1.24, pp. 381–382, used in the replacement
    of the compact flat norm in 4.3.11, p. 448. *)
Lemma slice_integral_gauge_nonnegative (T : C) : (0 <= slice_integral_gauge T)%E.
Proof.
rewrite /slice_integral_gauge; case: pselect=> h; last exact: lexx.
have hSize := @IntegralFlatSize.laws R h2 N k U hU K T h.
change ((0:R)%:E <= (@IntegralFlatSize.value R h2 N k U hU K T h)%:E)%E.
by rewrite lee_fin; exact: integral_flat_size_nonnegative hSize.
Qed.

(** Source for [slice_integral_gauge_zero]: supporting step for the integral
    flat size in Federer 4.1.24, pp. 381–382, used in the replacement of the
    compact flat norm in 4.3.11, p. 448. *)
Lemma slice_integral_gauge_zero : slice_integral_gauge 0 = 0%E.
Proof.
have h0 := @integral_flat_current_zero_supported R h2 N U hU K k.
rewrite (slice_integral_gauge_value h0).
by rewrite (integral_flat_size_zero_current (@IntegralFlatSize.laws R h2 N k U hU K 0 h0)).
Qed.

(** Source for [slice_integral_gauge_distance]: the original complete
    distance on integral flat chains in 4.1.24, p. 382. *)
Lemma slice_integral_gauge_distance (A B : G) :
  slice_integral_gauge (inc A-inc B) = (mdist A B)%:E.
Proof.
have hAB := @integral_flat_current_subtract_supported R h2 N U hU K k (inc A) (inc B)
  (additive_subgroup_representation_member hG A)
  (additive_subgroup_representation_member hG B).
rewrite (slice_integral_gauge_value hAB).
by rewrite (@integral_flat_current_distance_value R h2 N k U hU K A B hAB).
Qed.

(** Source for [slice_integral_gauge_triangle]: supporting step for the
    integral flat size in Federer 4.1.24, pp. 381–382, used in the replacement
    of the compact flat norm in 4.3.11, p. 448. *)
Lemma slice_integral_gauge_triangle (A B D : C) :
  IFlat A -> IFlat B -> IFlat D ->
  (slice_integral_gauge (A-B) <= slice_integral_gauge (D-A) + slice_integral_gauge (D-B))%E.
Proof.
move=> hA hB hD.
have [a <-] := additive_subgroup_representation_full hG hA.
have [b <-] := additive_subgroup_representation_full hG hB.
have [d <-] := additive_subgroup_representation_full hG hD.
rewrite !slice_integral_gauge_distance -EFinD lee_fin (@metric_sym R G d a).
exact: (@metric_triangle R G a d b).
Qed.

(** Source for [slice_integral_gauge_ordinary_bound]: the ordinary
    flat norm admits each rectifiable pair in 4.1.24, p. 382. *)
Lemma slice_integral_gauge_ordinary_bound (A B : G) :
  (FK (inc A-inc B) <= (mdist A B)%:E)%E.
Proof.
have hAB := @integral_flat_current_subtract_supported R h2 N U hU K k (inc A) (inc B)
  (additive_subgroup_representation_member hG A)
  (additive_subgroup_representation_member hG B).
exact: (ordinary_flat_le_integral_flat_size hAB
  (@integral_flat_current_distance_specification R h2 N k U hU K A B)).
Qed.
End SliceIntegralGauge.
