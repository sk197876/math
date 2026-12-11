(** Federer 4.1.31(2), pp. 389–390. The same example may use all of
    E^2 as ambient space. In the open rectangle (0,1) x (-2,2) the
    boundary support is exactly the sine graph. What remains of the
    support is closed, including the three edges of the bounded
    subgraph. The boundary current is a locally flat cycle. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRealPlane RealMetricBackground RealOpenIntervals RealTrigonometryUP RealTrigonometrySealed
  MetricCartesianProductUP LipschitzUP NormMetricScaleContinuity InnerOwnNormBoundary
  CurrentSpaces CurrentBoundary CurrentBoundarySquared EuclideanCharacteristicCurrent
  CurrentCharacteristicBoundarySupport FlatCurrentsUP FlatCurrentScalarClosure
  CharacteristicBoundaryTwoSidedSupport ReciprocalSineSubgraphCycle ReciprocalSineComponentLength
  ReciprocalSineComponentBoundarySupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Geometry.
Variable R : realType.
Local Notation X := (R_n R 2).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 2)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 2)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := ([the metricType R of inner_metric_space (@euclidean_inner_productP R 2)]).
Local Notation L := ([the metricType R of real_line_metric R]).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation sine := (@RealTrigonometry.sine R).
Local Notation ht := (@euclidean_real_plane_is_metric_product R).
Local Notation G := (@reciprocal_sine_component R).
Local Notation A := (@reciprocal_sine_subgraph R).
Local Notation Q := ((fstp @^-1` (real_open_interval (0:R) 1)) `&`
  (sndp @^-1` (real_open_interval (-2:R) 2))).

(** Source for [reciprocal_sine_regular_rectangle_open]: the regular
    rectangle contains the whole graph, including its extrema.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_regular_rectangle_open : @open XT Q /\ G `<=` Q.
Proof.
split.
- apply: (@inner_own_norm_open_iff R X (@euclidean_inner_product R 2)
    (@euclidean_inner_productP R 2) Q).1.
  have hFirst : continuous (fun z:E=>(fstp z:real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R E L fstp 1 (@ler01 R)) => z w.
    exact: (metric_product_first_nonexpanding ht).2 z w Logic.I Logic.I.
  have hSecond : continuous (fun z:E=>(sndp z:real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R E L sndp 1 (@ler01 R)) => z w.
    exact: (metric_product_second_nonexpanding ht).2 z w Logic.I Logic.I.
  apply:openI.
  + exact: ((continuousP fstp).1 hFirst _ (@real_open_interval_open R 0 1)).
  + exact: ((continuousP sndp).1 hSecond _ (@real_open_interval_open R (-2) 2)).
- move=> z [/andP hx hGraph].
  have hAbs := real_sine_bound (@RealTrigonometry.laws R) ((fstp z)^-1).
  rewrite -hGraph ler_norml in hAbs; have /andP [hy0 hy1] := hAbs.
  split; first exact hx; split; lra.
Qed.

Variable h2 : (1+1:R)!=0.
Local Notation Full := (fun _:X=>True).
Local Notation hFull := (fun x (_:True)=>norm_full_domain_interior NX x).
Local Notation T := (@euclidean_characteristic_current R h2 2 A (@reciprocal_sine_subgraph_measurable R)).
Local Notation Gamma := (@current_boundary R h2 2 1 Full hFull T).
Local Notation S := (@current_support R h2 2 Full hFull 1 Gamma).

(** Source for [reciprocal_sine_support_in_regular_rectangle]: the
    cycle's support in the regular rectangle consists exactly of the
    graph. Off the graph the upper and lower open sets separate it.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem reciprocal_sine_support_in_regular_rectangle : S `&` Q = G.
Proof.
apply/seteqP; split.
- move=> z [hs [[hx0 hx1] [hy0 hy1]]].
  have hBd := @euclidean_characteristic_boundary_support R h2 1 A
    (@reciprocal_sine_subgraph_measurable R) z hs.
  split; first by apply/andP.
  case: (ltgtP (sndp z) (sine ((fstp z)^-1))) => [hLo|hHi|hEq]; last exact hEq.
  + have hA : A z := conj hx0 (conj hx1 (conj hy0 (conj hy1 hLo))).
    exact: False_ind _ (@reciprocal_sine_below_outside_closure R z hA hBd.2).
  + exact: False_ind _ (@reciprocal_sine_above_outside_closure R z (conj hx0 hHi) hBd.1).
- move=> z hz; split; first exact: (@reciprocal_sine_graph_boundary_support R h2 z hz).
  exact: (reciprocal_sine_regular_rectangle_open.2 z hz).
Qed.

(** Source for [reciprocal_sine_extraneous_support_closed]: the full
    plane endpoint has closed extraneous support, vanishing boundary,
    and local flatness, as required in 4.1.31(2), p. 389. *)
Theorem reciprocal_sine_extraneous_support_closed :
  @closed XT (S `\` G) /\ @is_locally_flat_current R h2 2 1 Full hFull Gamma /\
  @current_boundary R h2 2 0 Full hFull Gamma=0.
Proof.
have hOutside : S `\` G = S `&` ~` Q.
  rewrite -reciprocal_sine_support_in_regular_rectangle; apply/seteqP; split.
  - move=> z [hs hn]; split; first exact hs; move=>hq; exact: hn (conj hs hq).
  - move=> z [hs hn]; split; first exact hs; move=>h; exact: hn h.2.
have hOpen := @full_current_support_complement_open R h2 2 1 Gamma.
have hClosed := open_closedC hOpen; rewrite setCK in hClosed.
split; first by rewrite hOutside; exact: closedI hClosed (open_closedC reciprocal_sine_regular_rectangle_open.1).
have [_ [hFlat hCycle]] := @reciprocal_sine_subgraph_flat_cycle R h2.
split; last exact hCycle; move=> gamma.
exact: (@flat_current_scalar_multiplier R h2 2 1 Full hFull gamma Gamma hFlat).
Qed.
End Geometry.
