(** Federer 4.1.31(1)–(2), p. 389. The component in the oscillating
    graph example cannot act on all test forms by the ordinary
    oriented Hausdorff integral, for either orientation. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanRealPlane RealMetricBackground RealOpenIntervals
  MetricCartesianProductUP LipschitzUP NormMetricScaleContinuity
  InnerOwnNormBoundary InnerOwnNormTopology EuclideanClosedSupportTubeNorm HausdorffMeasure
  CurrentSpaces CurrentCoefficientNorms SubmanifoldOrientationCurrentUP SubmanifoldOrientationUP
  ReciprocalSineComponentLength OrientedHausdorffActionRequiresFiniteMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Obstruction.
Variable R : realType.
Local Notation X := (R_n R 2).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 2)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 2)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := ([the metricType R of inner_metric_space (@euclidean_inner_productP R 2)]).
Local Notation L := ([the metricType R of real_line_metric R]).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation B := (@reciprocal_sine_component R).
Local Notation K := (@reciprocal_sine_component_box R).
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [reciprocal_sine_component_domain]: the open rectangle
    used for the omission in 4.1.31(2), p. 389. *)
Definition reciprocal_sine_component_domain : set X :=
  [set z | (-1 < fstp z < 1)%R /\ (-2 < sndp z < 2)%R].
Local Notation U := reciprocal_sine_component_domain.

(** Source for [reciprocal_sine_component_interior]: the example's
    ambient rectangle is an open domain for the original test forms.
    See Federer 4.1.31(1)–(2), p. 389. *)
Lemma reciprocal_sine_component_interior x : U x -> norm_domain_interior NX U x.
Proof.
move=> hx.
have ht := @euclidean_real_plane_is_metric_product R.
have hFirst : continuous (fun z:E => (fstp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L fstp 1 (@ler01 R)) => z w.
  exact: (metric_product_first_nonexpanding ht).2 z w Logic.I Logic.I.
have hSecond : continuous (fun z:E => (sndp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L sndp 1 (@ler01 R)) => z w.
  exact: (metric_product_second_nonexpanding ht).2 z w Logic.I Logic.I.
have hE : U = (fstp @^-1` (real_open_interval (-1) 1)) `&`
    (sndp @^-1` (real_open_interval (-2) 2)).
  apply/seteqP; split=> z [ha hb].
  - split; [exact: (andP ha)|exact: (andP hb)].
  - split; [apply/andP; exact ha|apply/andP; exact hb].
have hOpen : @open E U.
  rewrite hE; apply: openI.
  - exact: ((continuousP fstp).1 hFirst _ (@real_open_interval_open R (-1) 1)).
  - exact: ((continuousP sndp).1 hSecond _ (@real_open_interval_open R (-2) 2)).
have hNormOpen := (@inner_own_norm_open_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) U).1 hOpen.
apply: (@norm_domain_interior_neighbourhood R X NX hNX U x).2.
exact: open_nbhs_nbhs (conj hNormOpen hx).
Qed.
Local Notation hU := reciprocal_sine_component_interior.
Variable h2 : (1+1:R)!=0.
Local Notation hVN := (@current_vector_mass_real_norm R h2 2 1).

(** Source for [reciprocal_sine_component_no_global_action]: the
    expression (H¹ restricted to C) wedge zeta in 4.1.31(2), p. 389,
    does not define a global test action on this U. Every orientation
    is covered. The obstruction is the actual infinite-length compact
    rectangle, not a discontinuity of a chosen coordinate field. *)
Theorem reciprocal_sine_component_no_global_action (zeta:BT -> real_norm_metric_space hVN) :
  @is_submanifold_orienting_field R h2 2 1 B zeta ->
  ~ exists T:@current_space R h2 2 U hU 1,
    @is_submanifold_orientation_current R h2 2 1 U hU B zeta T.
Proof.
move=> hz [T hT].
have [hCompact hIn] := reciprocal_sine_component_box_compact R.
have hNormCompact := (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) K).1 hCompact.
have hFinite := @oriented_hausdorff_action_requires_local_finiteness R h2 2 1
  U B hU zeta T (submanifold_orienting_unit hz) hT K hNormCompact hIn.
by rewrite inner_own_norm_hausdorff setIC (@reciprocal_sine_component_box_length R) ltxx in hFinite.
Qed.
End Obstruction.
