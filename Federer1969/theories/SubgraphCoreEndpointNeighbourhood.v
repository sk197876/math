(** Federer (1969), 4.5.9(5), p. 492. A point of a vertical
    endpoint graph inside the selected open ball has room for a
    product neighbourhood of its base point and height. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness CompactTube
  EuclideanBlockCoordinates EuclideanBlockNormTopology EuclideanBlockLinearMaps
  MetricClosedBalls NormalTopSlab.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_endpoint_product_neighbourhood]: the
    projection step on p. 492 uses nearby values of the endpoint
    graph that remain in the open ball around the original point. *)
Lemma subgraph_core_endpoint_product_neighbourhood (R : realType) n
    (O : set (real_norm_metric_space (inner_norm_real_norm
      (@euclidean_inner_productP R (n+1))))) (a : R_n R (n+1)) :
  open O -> O a ->
  exists d e : R, (0 < d /\ 0 < e) /\
    forall (x : R_n R n) (y : R_n R 1),
      @metric_closed_ball R (real_norm_metric_space (inner_norm_real_norm
        (@euclidean_inner_productP R n))) (@normal_top_projection R n a) d x ->
      @metric_closed_ball R (real_norm_metric_space (inner_norm_real_norm
        (@euclidean_inner_productP R 1))) ((@euclidean_block_split R n 1 a).2) e
          y ->
      O (@euclidean_block_join R n 1 (x,y)).
Proof.
move=> hO ha.
pose X := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n)).
pose Y := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R 1)).
pose Z := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R (n+1))).
pose join (z : X*Y) : Z := @euclidean_block_join R n 1 z.
pose v := @euclidean_block_split R n 1 a.
have hJoin : continuous join := @euclidean_block_join_norm_continuous R n 1.
have hPre : open (join @^-1` O) := (@continuousP _ _ _).1 hJoin _ hO.
have hv : (join @^-1` O) v.
  change (O (@euclidean_block_join R n 1 v)).
  by rewrite /v euclidean_block_splitK.
have [V [W [hV [hW [hvV [hvW hInside]]]]]] :=
  @open_product_rectangle_at X Y (join @^-1` O) v.1 v.2 hPre hv.
have hVb : nbhs (v.1 : X) V by move: hV; rewrite openE=> h; exact: h _ hvV.
have hWb : nbhs (v.2 : Y) W by move: hW; rewrite openE=> h; exact: h _ hvW.
have [d hd hD] := (metricType_numDomainType.nbhs_mdistP (v.1 : X) V).1 hVb.
have [e he hE] := (metricType_numDomainType.nbhs_mdistP (v.2 : Y) W).1 hWb.
have hd2 : 0 < d/2 by rewrite divr_gt0 // ltr0n.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
exists (d/2), (e/2); split; first by split.
move=> x y hx hy; apply: (hInside (x,y)); split.
- apply: hD; change (mdist (v.1 : X) x < d).
  have hd' : d/2 < d by lra.
  exact: le_lt_trans hx hd'.
apply: hE; change (mdist (v.2 : Y) y < e).
have he' : e/2 < e by lra.
exact: le_lt_trans hy he'.
Qed.
