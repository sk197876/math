(** MK2, Corollary 3.17. Restrict the locally extended graph
    to its compact comparison domain and take its image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassZeroTopology
  NormBoundedLinearTopology RelativeClassUP EuclideanDistributionMeasureContext
  FiniteCoordinates FiniteNormEquivalence.
From MK2 Require Import ReachGraphCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachCompactGraph.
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
Local Notation XM := (real_norm_metric_space GX).
Local Notation EX := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).

Lemma mk2_graph_relative_continuous (A K : set VM) (f : V -> W) k :
  @norm_class_relative R V W NV NW GV GW A A f k -> K `<=` A ->
  {within K, continuous (Iota f : VM -> XM)}.
Proof.
move=> hRel hKA; apply/subspace_continuousP=> x hx.
have [U [g [hxU [hg hMatch]]]] := hRel x (hKA x hx).
have hEq z (hz : K z) (hzU : U z) : Iota g z=Iota f z.
  by rewrite /mk2_graph_inclusion (hMatch z (hKA z hz) hzU).2.
have hG := @mk2_graph_inclusion_class R m q U g k hg.
have hOpen := @norm_class_zero_domain_open R V X NV NX GV U (Iota g) (norm_class_continuous hG).
move=> T hT.
have hTg : nbhs (Iota g x : XM) T by rewrite hEq.
have hNear := @norm_class_zero_continuous_at R V X NV NX GV GX U (Iota g) x
  (norm_class_continuous hG) hxU T hTg.
have hUN := open_nbhs_nbhs (conj hOpen hxU).
change (\forall z \near within K (nbhs x), T (Iota f z)).
rewrite near_withinE.
apply: (filterS _ (filterI hUN hNear))=> z [hzU hzT] hzK.
change (T (Iota f z)); rewrite -(hEq z hzK hzU).
exact hzT.
Qed.

Lemma mk2_compact_graph_piece (A K : set VM) (f : V -> W) k :
  @norm_class_relative R V W NV NW GV GW A A f k -> K `<=` A -> compact K ->
  @compact [the topologicalType of EX] (Iota f @` K).
Proof.
move=> hRel hKA hK.
have hCont := @mk2_graph_relative_continuous A K f k hRel hKA.
have hCompact : @compact [the topologicalType of XM] (Iota f @` K) := continuous_compact hCont hK.
have hImage := @continuous_compact XM EX (fun x=>x) _
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R (m+q))) hCompact.
by rewrite image_id in hImage.
Qed.

Lemma mk2_compact_base_ball (a : V) (r : R) : @compact [the topologicalType of VM] [set x | NV (x-a)<=r].
Proof.
exact: (@finite_norm_closed_ball_compact R V m (@coordinate_basis R m) (@coordinate_basisP R m) NV GV a r).
Qed.
End ReachCompactGraph.
