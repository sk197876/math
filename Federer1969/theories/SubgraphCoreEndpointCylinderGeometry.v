(** Federer (1969), 4.5.9(5), pp. 491–493. The exact Euclidean
    vertical cylinder estimates with the projection p from 4.5.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp cardinality
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanBlockCoordinates EuclideanSquaredProduct
  SquaredMetricProductUP SquaredMetricProductLaws MetricCartesianProductUP
  EuclideanOneNormDifferential EuclideanCoordinateCubeLaws FiniteCoordinates
  NormalTopSlab MetricProductRectangles MetricClosedBalls
  MeasureUP MeasureBasic HausdorffMeasure HausdorffLengthUP
  HausdorffDiameterCost HausdorffSubcriticalMetricDensity CaratheodoryLimitUP
  HausdorffProductSliceMeasure HausdorffProductNullFactor
  MetricScaleEnvelopeUP MetricScaleEnvelope MetricScaleCutoffCost
  EuclideanProductCoefficient NonnegativeSum
  SubgraphCoreEndpointCylinderContent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointCylinderGeometry.
Variable R : realType.
Variable n : nat.
Local Notation H d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (H (n+1))).
Local Notation Z := (inner_metric_space (H n)).
Local Notation W := (inner_metric_space (H 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation v := (fun x : X => (@euclidean_block_split R n 1 x).2).
Local Notation pair := (fun (u : W) (x : Z) =>
  @euclidean_block_join R n 1 (x,u)).

(** Source for [subgraph_core_endpoint_vertical_product]: the
    identification of p^-1(N) with the product N times R on p. 491,
    with the vertical coordinate supplied as the Euclidean factor. *)
Lemma subgraph_core_endpoint_vertical_product : is_squared_metric_product
    pair v (p : X -> Z).
Proof.
have h := @euclidean_blocks_are_squared_metric_product R n 1.
constructor.
- move=> u x; exact: (squared_product_second_pair_law h x u).
- move=> u x; exact: (squared_product_first_pair_law h x u).
- exact: (squared_product_recovery_law h).
move=> u x w y; rewrite (squared_product_distance_law h).
by rewrite addrC.
Qed.

(** Source for [subgraph_core_endpoint_projection_distance]: both
    projections of the cylinder on p. 493 are nonexpanding. *)
Lemma subgraph_core_endpoint_projection_distance (a y : X) :
  mdist (p a : Z) (p y : Z) <= mdist a y /\ mdist (v a) (v y) <= mdist a y.
Proof.
have h := squared_metric_product_cartesian
  subgraph_core_endpoint_vertical_product.
have hP := (metric_product_second_nonexpanding h).2 a y I I.
have hV := (metric_product_first_nonexpanding h).2 a y I I.
by rewrite mul1r in hP hV; split.
Qed.

(** Source for [subgraph_core_endpoint_vertical_preimage_null]:
    the exceptional set p^-1(N) in Federer 4.5.9(5), pp. 491 and
    493 has zero Hausdorff measure by 2.10.45 and zero content. *)
Lemma subgraph_core_endpoint_vertical_preimage_null j (N : set Z) :
  @hausdorff_measure R Z j N = 0%E ->
  @hausdorff_scale_measure R X (j+1)%N +oo (p @^-1` N) = 0%E.
Proof.
move=> hN.
pose S := p @^-1` N.
have hH := @hausdorff_product_slice_null_factor R 1 j X Z pair v p
  subgraph_core_endpoint_vertical_product N hN (@setT W).
have e : metric_product_rectangle v (p : X -> Z) setT N = S.
  by apply/seteqP; split=> x; [case|split].
rewrite /hausdorff_product_slice_measure e in hH.
pose phi := @hausdorff_scale_measure R X (j+1)%N +oo.
have hPhi : @is_metric_scale_envelope R X (@nonempty_metric_sets R X)
    (fun z => val z) (fun z => hausdorff_diameter_cost (j+1)%N (val z))
    +oo%E phi := @metric_scale_envelope_specification R X _ _ _ +oo%E.
have hm := metric_scale_envelope_is_measure hPhi
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
have hD := @hausdorff_measure_specification R X (j+1)%N.
have hBound := caratheodory_limit_upper hD S (ltry (0:R)) hPhi.
apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
by rewrite -hH.
Qed.

(** Source for [subgraph_core_endpoint_vertical_ball_content]: the
    portion of the cylinder above a covered base set inside the
    centered ball on p. 493. Its vertical range has width 2p. *)
Lemma subgraph_core_endpoint_vertical_ball_content j (a : X)
    (V : set Z) (s b : R) (I : set Z) (r : Z -> R) :
  0 < s -> 0 < b -> countable I ->
  (forall i, I i -> 0 < r i <= b * s) ->
  V `<=` \bigcup_(i in I) metric_closed_ball i (r i) ->
  (@hausdorff_scale_measure R X (j+1)%N +oo
     ((p @^-1` V) `&` metric_closed_ball a s) <=
    (euclidean_product_upper_coefficient R 1 j * ((2 + 2 * b) * s) *
      (hausdorff_normalisation R j * 2^+j))%:E *
     nonnegative_sum I (fun i => (r i ^+ j)%:E))%E.
Proof.
move=> hs hb hCount hR hV.
pose l := (v a) ord0 - s.
pose o : W := [ffun _ => l].
pose Q := [set y : W | forall i, l <= y i <= l + 2 * s].
have hOrigin i : o i = l by rewrite /o ffunE.
have hTwo : 0 <= (2:R) * s by rewrite mulr_ge0 ?ler0n ?ltW.
have hQ := @euclidean_coordinate_cube_laws R 1 o l (2 * s) hOrigin hTwo.
have hCover : (p @^-1` V) `&` metric_closed_ball a s `<=`
    metric_product_rectangle v (p : X -> Z) Q V.
  move=> y [hY hy]; split; last exact hY.
  move=> i; rewrite (ord1 i).
  have hDist := le_trans (subgraph_core_endpoint_projection_distance a y).2 hy.
  have eCoord : (v a - v y) ord0 = v a ord0 - v y ord0 by rewrite !ffunE.
  move: hDist; rewrite inner_metric_distanceE euclidean_one_norm_coordinate
    eCoord ler_norml => /andP [hL hU].
  have e : v a ord0 - s + 2 * s = v a ord0 + s by ring.
  rewrite /l e; apply/andP; split.
  - rewrite lerBlDr addrC.
    by move: hU; rewrite lerBlDr.
  by move: hL; rewrite lerBrDr addrC -lerBlDr.
pose phi := @hausdorff_scale_measure R X (j+1)%N +oo.
have hm : is_measure phi := @metric_scale_envelope_measure R X
  (@nonempty_metric_sets R X) (fun z => val z)
  (fun z => hausdorff_diameter_cost (j+1)%N (val z)) +oo%E
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
apply: le_trans (measure_mono hm hCover) _.
exact: (@subgraph_core_endpoint_cylinder_content R j X Z pair v p
  subgraph_core_endpoint_vertical_product V Q o (@coordinate_basis R 1)
  s b I r hQ hs hb hCount hR hV).
Qed.
End SubgraphCoreEndpointCylinderGeometry.
