(** Federer 4.1.31(2), pp. 389–390. In the project's counterexample
    to the ambient comparison, the graph of sin(1/x) lies in the support
    of the boundary of the characteristic current of its subgraph.
    Every neighbourhood of a graph point meets the interior of the
    subgraph below the graph and the interior of its complement above. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRealPlane EuclideanRealPlaneTopology RealMetricBackground
  RealTrigonometryUP RealTrigonometrySealed RealTrigonometryBasic
  RealOpenIntervals ScalarOpenConvexInterval MetricCartesianProductUP LipschitzUP NormMetricScaleContinuity TopologicalProductMaps
  ContinuousStrictOrderNeighbourhood InnerOwnNormBoundary CurrentSpaces CurrentBoundary
  EuclideanCharacteristicCurrent CurrentCharacteristicBoundarySupport MeasureUP EuclideanLebesgueDimensions
  CharacteristicBoundaryTwoSidedSupport ReciprocalSineComponentLength ReciprocalSineSubgraphCycle.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Support.
Variable R : realType.
Local Notation X := (R_n R 2).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 2)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 2)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := ([the metricType R of inner_metric_space (@euclidean_inner_productP R 2)]).
Local Notation L := ([the metricType R of real_line_metric R]).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation pair := (@euclidean_real_plane_pair R).
Local Notation sine := (@RealTrigonometry.sine R).
Local Notation A := (@reciprocal_sine_subgraph R).
Local Notation G := (@reciprocal_sine_component R).
Local Notation Ep := ([set z:X | 0<fstp z /\ sine ((fstp z)^-1)<sndp z]).
Local Notation ht := (@euclidean_real_plane_is_metric_product R).

(** Source for [reciprocal_sine_above_open]: strict separation from
    the graph persists on the positive half-plane in the example.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_above_open : @open XT Ep.
Proof.
apply: (@inner_own_norm_open_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) Ep).1.
have hFirst : continuous (fun z:E => (fstp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L fstp 1 (@ler01 R)) => z w.
  exact: (metric_product_first_nonexpanding ht).2 z w Logic.I Logic.I.
have hSecond : continuous (fun z:E => (sndp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L sndp 1 (@ler01 R)) => z w.
  exact: (metric_product_second_nonexpanding ht).2 z w Logic.I Logic.I.
have hSin : continuous (fun t:L => (sine t:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R L L sine 1 (@ler01 R)) => s t.
  rewrite !real_line_metric_distanceE mul1r; exact: (@real_sine_nonexpanding R s t).
rewrite openE => z [hx hy].
have hInv : {for z,continuous (fun w:E=>((fstp w)^-1:real_line_metric R))}.
  exact: (@continuousV R E (fun w=>(fstp w:R^o)) z (lt0r_neq0 hx) (hFirst z)).
have hTop := continuous_comp hInv (hSin ((fstp z)^-1)).
apply: filterI; first exact: (@continuous_strict_order_neighbourhood R E (fun _=>0) fstp z
  (@cst_continuous E (real_line_metric R) 0 z) (hFirst z) hx).
exact: (@continuous_strict_order_neighbourhood R E (fun w=>sine ((fstp w)^-1)) sndp z
  hTop (hSecond z) hy).
Qed.

(** Source for [reciprocal_sine_above_outside_closure]: an open upper
    point is outside the closed support bound A-bar of 4.1.26, p. 384. *)
Lemma reciprocal_sine_above_outside_closure z : Ep z -> ~(@closure XT A) z.
Proof.
move=> hz hCl; have [w [hwA hwE]] := hCl Ep (open_nbhs_nbhs (conj reciprocal_sine_above_open hz)).
have [hx [hx1 [hy0 [hy1 hy]]]] := hwA.
have [_ hw] := hwE; have hBad := lt_trans hy hw; by rewrite ltxx in hBad.
Qed.

(** Source for [reciprocal_sine_below_outside_closure]: the lower
    region is open, so its points avoid the closure of its complement.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_below_outside_closure z : A z -> ~(@closure XT (~` A)) z.
Proof.
move=> hz hCl.
have hOpen := (@inner_own_norm_open_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) A).1 (@reciprocal_sine_subgraph_open R).
have [w [hwC hwA]] := hCl A (open_nbhs_nbhs (conj hOpen hz)).
exact: hwC hwA.
Qed.

(** Source for [reciprocal_sine_graph_two_sides]: every open
    neighbourhood of an actual graph point contains vertical translates
    with positive and negative height increments, both within U.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_graph_two_sides z : G z -> forall W:set XT, open W -> W z ->
    (exists u,W u /\ ~(@closure XT A) u) /\
    (exists v,W v /\ ~(@closure XT (~` A)) v).
Proof.
move=> [/andP [hx0 hx1] hGraph] W hW hWz.
pose x := fstp z; pose y := sndp z.
have hy : -1 <= y <= 1.
  have hAbs := real_sine_bound (@RealTrigonometry.laws R) ((fstp z)^-1).
  rewrite /y hGraph; by rewrite ler_norml in hAbs.
have hWI := (@inner_own_norm_open_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) W).2 hW.
have hF : continuous (fun t:L=>(x,t)).
  apply: topological_pair_continuous; [exact: cst_continuous|by move=> t].
have hPath : continuous (fun t:L=>pair x t).
  move=> t; exact: continuous_comp (hF t) (@euclidean_real_plane_pair_continuous R (x,t)).
have hWpair : W (pair x y) by rewrite /x /y (metric_product_pair_coordinates ht).
pose J := [set t:L | W (pair x t)] `&` real_open_interval (-2) 2.
have hJ : open J.
  apply: openI; last exact: real_open_interval_open.
  exact: ((continuousP (fun t:L=>pair x t)).1 hPath W hWI).
have hJy : J y.
  split; first exact hWpair.
  have /andP [hy0 hy1] := hy; split; lra.
have [d [hd [[hDown [hDownLo hDownHi]] [hUp _]]]] := @scalar_open_member_neighbours R J y hJ hJy.
split.
- exists (pair x (y+d)); split; first exact hUp.
  apply: reciprocal_sine_above_outside_closure.
  rewrite /= (metric_product_first_pair ht) (metric_product_second_pair ht).
  split; first exact hx0.
  have hxy : sine (x^-1) = y := esym hGraph.
  by rewrite hxy ltrDl.
- exists (pair x (y-d)); split; first exact hDown.
  apply: reciprocal_sine_below_outside_closure.
  change (0 < fstp (pair x (y-d)) /\ fstp (pair x (y-d)) < 1 /\
    -2 < sndp (pair x (y-d)) /\ sndp (pair x (y-d)) < 2 /\
    sndp (pair x (y-d)) < sine ((fstp (pair x (y-d)))^-1)).
  rewrite (metric_product_first_pair ht) (metric_product_second_pair ht).
  split; first exact hx0; split; first exact hx1; split; first exact hDownLo; split; first exact hDownHi.
  have hxy : sine (x^-1) = y := esym hGraph.
  by rewrite hxy ltrBlDl ltrDr.
Qed.

Variable h2 : (1+1:R)!=0.
Local Notation Full := (fun _:X =>True).
Local Notation hFull := (fun x (_:True) =>norm_full_domain_interior NX x).
Local Notation T := (@euclidean_characteristic_current R h2 2 A (@reciprocal_sine_subgraph_measurable R)).
Local Notation S := (@current_support R h2 2 Full hFull 1 (@current_boundary R h2 2 1 Full hFull T)).

(** Source for [reciprocal_sine_graph_boundary_support]: the graph
    actually lies in the support of the flat cycle in this example.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem reciprocal_sine_graph_boundary_support : G `<=` S.
Proof.
move=> z hz; apply: (@characteristic_boundary_two_sided_support R h2 1 A
  (@reciprocal_sine_subgraph_measurable R) z).
exact: reciprocal_sine_graph_two_sides hz.
Qed.
End Support.
