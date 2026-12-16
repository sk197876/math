(** MK2, Corollary 3.17. When the radius is infinity the
    full graph is closed, and the uniqueness assertion
    gives the stated lower bound for its reach. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormClassZeroTopology NormRegularity NormDifferentialUP
  EuclideanBlockNormTopology EuclideanBlockCoordinates EuclideanDistributionMeasureContext
  ContinuousClosedGraph TopologicalProductMaps InnerNearestUP WhitneyNearestCenters.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition.
From MK2 Require Import ReachGraphCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachWholeGraph.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation VM := (real_norm_metric_space GV).
Local Notation WM := (real_norm_metric_space GW).
Local Notation XM := (real_norm_metric_space GX).
Local Notation E := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation splitBlocks := (@euclidean_block_split R m q).
Local Notation joinBlocks := (@euclidean_block_join R m q).

Lemma mk2_closed_whole_graph (f : V -> W) :
  norm_class GV GW setT f 0%N -> @closed [the topologicalType of E] (Iota f @` setT).
Proof.
move=> hf.
have hF : continuous (f : VM->WM).
  move=> x; exact (@norm_class_zero_continuous_at R V W NV NW GV GW setT f x (norm_class_continuous hf) Logic.I).
pose T := [the topologicalType of (WM*VM)%type].
have hGraph : @closed T [set p:WM*VM | p.1=f p.2].
  exact: continuous_map_closed_graph (@metric_hausdorff R WM) hF.
pose F (x:E) : WM*VM := let b:=splitBlocks x in (b.2,b.1).
have hSplit : continuous (fun z:E => (splitBlocks z:VM*WM)).
  move=> z.
  exact: continuous_comp (@euclidean_distribution_inner_to_norm R (m+q) z)
    (@euclidean_block_split_norm_continuous R m q (z:XM)).
have hCont : continuous F.
  apply: topological_pair_continuous=> x.
  - exact: continuous_comp (hSplit x) (@second_projection_continuous VM WM (splitBlocks x)).
  - exact: continuous_comp (hSplit x) (@first_projection_continuous VM WM (splitBlocks x)).
have he : Iota f @` setT = F @^-1` [set p:WM*VM | p.1=f p.2].
  apply/seteqP; split.
  - move=> z [x _ <-].
    change ((splitBlocks (Iota f x)).2=f ((splitBlocks (Iota f x)).1)).
    by rewrite /mk2_graph_inclusion euclidean_block_joinK.
  - move=> z hz.
    have hZ : (splitBlocks z).2=f (splitBlocks z).1 := hz.
    exists (splitBlocks z).1; first exact I.
    by rewrite /mk2_graph_inclusion -hZ -surjective_pairing euclidean_block_splitK.
rewrite he; apply: preimage_closed; last exact hGraph.
by move=> z _; exact: hCont z.
Qed.

Lemma mk2_whole_graph_reach_lower (f : V->W) rho :
  norm_class GV GW setT f 0%N ->
  (forall (y:E) (x:V), is_inner_nearest hX y (Iota f @` setT) (Iota f x) ->
    NX (y-Iota f x)<rho -> federer1959_unique_nearest (Iota f @` setT) y (Iota f x)) ->
  (rho%:E <= federer1959_reach (Iota f @` setT))%E.
Proof.
move=> hf hUnique.
pose M : set E := Iota f @` setT.
have hClosed : closed M := mk2_closed_whole_graph hf.
have hNonempty : M !=set0 by exists (Iota f 0); exists 0.
apply: (@federer1959_reach_lower R (m+q) M rho)=> y hy.
have [a ha] := @whitney_nearest_point_exists R (m+q) M hClosed hNonempty y.
have hm := inner_nearest_member_law ha.
have hDist := (@federer1959_distance_nearest R (m+q) M y a hm).2 ha.
rewrite hDist lte_fin in hy.
have [x _ hx] := hm.
exists a.
by rewrite -hx in ha hy *; exact: hUnique y x ha hy.
Qed.
End ReachWholeGraph.
