(** Federer (1969), 4.5.9, p. 487. Radon measures on the base push
    forward to Radon measures on the graph of a locally Lipschitz
    function. This supplies the representing measures for the graph
    contractions by 2.2.17, p. 72. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP MetricLocalLipschitzContinuity CurrentDomain CurrentDomainGeometry
  EuclideanFullDomainMeasure EuclideanFullDomainCompactFunctions
  ProperMapUP RadonProperPushforward
  RadonMeasureUP MeasureUP MeasurePushforward SubtypeCompactHausdorff
  IsotropyGroupTopology
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient SubgraphGraphMap
  SubgraphShearLipschitz SubgraphGraphSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section SubgraphGraphRadon.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation p := (@normal_top_projection R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).

(** Source for [subgraph_graph_lift_proper]: the graph embedding used
    in the pushforward variation of Federer 4.5.9, pp. 486–487, is
    proper. On the whole-space subtype, projection of a compact set
    contains the closed preimage under the graph embedding. *)
Lemma subgraph_graph_lift_proper : continuous lift /\ is_proper_map lift.
Proof.
have hg : continuous (g : EZ -> EX) := metric_local_lipschitz_continuous_whole
  (federer_4_5_9_1_lipschitz hLip).
have hLift : continuous lift.
  move=> x; exact: (continuous_comp (hg x)
    (@euclidean_full_domain_point_continuous R (n + 1) (g x))).
split; first exact: hLift.
move=> K hK.
pose base := fun y : UT => (p (set_val y) : EZ).
have hP : continuous (p : EX -> EZ) := @subgraph_projection_continuous R n.
have hBase : continuous base.
  move=> y; exact: (continuous_comp (@set_type_val_continuous EX setT y)
    (hP (set_val y))).
have hBaseK : compact (base @` K).
  exact: continuous_compact (continuous_subspaceT hBase) hK.
have hKclosed := compact_closed
  (@set_type_hausdorff EX setT (@metric_hausdorff R EX)) hK.
have hPre : closed (lift @^-1` K).
  apply: preimage_closed hKclosed => x _; exact: hLift x.
have e : lift @^-1` K = (base @` K) `&` (lift @^-1` K).
  apply/seteqP; split=> [x hx|x [_ hx]] //.
  split=> //; exists (lift x) => //.
  change (p (g x) = x); by rewrite subgraph_graph_projection.
by rewrite e; exact: compact_closedI hBaseK hPre.
Qed.

(** Source for [subgraph_graph_lift_radon]: the graph image of a Radon
    measure is Radon, as used in the observations following Federer
    4.5.9 (1), pp. 486–487, by 2.2.17 and graph properness. *)
Lemma subgraph_graph_lift_radon (mu : set EZ -> \bar R) :
  is_measure mu -> is_radon_measure mu ->
  is_radon_measure (measure_pushforward lift mu).
Proof.
move=> hm hR; have [hc hp] := subgraph_graph_lift_proper.
exact: (@proper_continuous_radon_pushforward R EZ UT mu hm hR lift
  (@set_type_hausdorff EX setT (@metric_hausdorff R EX))
  (@current_domain_locally_compact R (n + 1) setT hU) hc hp).
Qed.

End SubgraphGraphRadon.
