(** Federer (1969), 4.5.9(5), p. 491. The inverse projection of
    the exceptional set in (17) is Hausdorff null by 2.10.45. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanBlockLinearMaps EuclideanBlockCoordinates
  EuclideanSquaredProduct
  SquaredMetricProductUP EuclideanMetricProduct MetricProductRectangles
  HausdorffMeasure HausdorffProductSliceMeasure HausdorffProductNullFactor
  NormalTopSlab.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.

(** Source for [subgraph_core_exceptional_cylinder_null]: if N
    is Hausdorff j-null in the base R^(j+1), the entire inverse
    image of N under p is Hausdorff (j+1)-null, as on p. 491. *)
Lemma subgraph_core_exceptional_cylinder_null (R : realType) (j : nat)
    (N : set (inner_metric_space (@euclidean_inner_productP R j.+1))) :
  @hausdorff_measure R
    [the metricType R of inner_metric_space (@euclidean_inner_productP R j.+1)]
    j N = 0%E ->
  @hausdorff_measure R
    [the metricType R of inner_metric_space (@euclidean_inner_productP R (j.+1 +
      1))]
    j.+1 ((@normal_top_projection R j.+1) @^-1` N) = 0%E.
Proof.
move=> hN.
pose P := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R (j.+1 + 1))].
pose Y := [the metricType R of inner_metric_space (@euclidean_inner_productP R
  j.+1)].
pose E := [the metricType R of inner_metric_space (@euclidean_inner_productP R
  1)].
pose swap (z : E) (x : Y) : P := @euclidean_block_join R j.+1 1 (x, z).
pose first (p : P) : E := (@euclidean_block_split R j.+1 1 p).2.
pose second (p : P) : Y := (@euclidean_block_split R j.+1 1 p).1.
have hSquare : @is_squared_metric_product R P E Y swap first second.
  have h := @euclidean_blocks_are_squared_metric_product R j.+1 1.
  constructor.
  - by move=> z x; rewrite /first /swap euclidean_block_joinK.
  - by move=> z x; rewrite /second /swap euclidean_block_joinK.
  - by move=> p; rewrite /swap /first /second euclidean_block_splitK.
  move=> z x w y; rewrite /swap [RHS]addrC.
  exact: (squared_product_distance_law h x z y w).
have h := @hausdorff_product_slice_null_factor R 1 j P Y
  swap first second hSquare N hN setT.
rewrite /hausdorff_product_slice_measure /metric_product_rectangle
  preimage_setT setTI addn1 in h.
exact h.
Qed.
