(** Federer (1969), 4.5.9(5), pp. 492–493. A ball cover of the
    projected endpoint set controls the Hausdorff content of its
    bounded vertical cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp cardinality
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanBoxUP
  EuclideanCubeProductFiniteCover EuclideanProductCoefficient
  EuclideanBallDiameter
  SquaredMetricProductUP MetricProductRectangles MetricClosedBalls
  HausdorffDiameterCost HausdorffSubcriticalMetricDensity HausdorffLengthUP
  MetricScaleEnvelopeUP MetricScaleEnvelope MetricScaleCutoffCost
  MeasureUP MeasureBasic MeasureIndexedCover NonnegativeSum
  NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_endpoint_cylinder_content]: the
    covering estimate of Federer 4.5.9(5), p. 493. Use the same
    finite vertical subdivision as in 2.10.45 and sum the costs
    over the selected base balls. *)
Theorem subgraph_core_endpoint_cylinder_content (R : realType) j
    (X Y : metricType R)
    (pair : inner_metric_space (@euclidean_inner_productP R 1) -> Y -> X)
    first second (hProduct : is_squared_metric_product pair first second)
    (V : set Y) (Q : set (inner_metric_space (@euclidean_inner_productP R 1)))
    origin axis (p b : R) (I : set Y) (r : Y -> R) :
  @is_euclidean_rectangular_box R 1 origin axis (fun _ => 2 * p) Q ->
  0 < p -> 0 < b -> countable I ->
  (forall i, I i -> 0 < r i <= b * p) ->
  V `<=` \bigcup_(i in I) metric_closed_ball i (r i) ->
  (hausdorff_scale_measure (j+1)%N +oo
    (metric_product_rectangle first second Q V) <=
    (euclidean_product_upper_coefficient R 1 j * ((2 + 2 * b) * p) *
      (hausdorff_normalisation R j * 2^+j))%:E *
    nonnegative_sum I (fun i => (r i ^+ j)%:E))%E.
Proof.
move=> hQ hp hb hCount hR hV.
pose phi := @hausdorff_scale_measure R X (j+1)%N +oo.
pose S i := metric_product_rectangle first second Q
  (metric_closed_ball i (r i)).
pose C := euclidean_product_upper_coefficient R 1 j * ((2 + 2 * b) * p) *
  (hausdorff_normalisation R j * 2^+j).
have hPhi : @is_metric_scale_envelope R X (@nonempty_metric_sets R X)
    (fun z => val z) (fun z => hausdorff_diameter_cost (j+1)%N (val z))
    +oo%E phi :=
  @metric_scale_envelope_specification R X _ _ _ +oo%E.
have hm := metric_scale_envelope_is_measure hPhi
  (fun z=> hausdorff_diameter_cost_nonnegative _ _).
have hC : 0 <= C.
  have hCoeff := ltW (euclidean_product_upper_coefficient_positive R 1 j).
  have hb' : 0 <= (2 + 2 * b : R) :=
    addr_ge0 (ler0n R 2) (mulr_ge0 (ler0n R 2) (ltW hb)).
  have hNorm := ltW (hausdorff_normalisation_positive R j).
  exact: mulr_ge0 (mulr_ge0 hCoeff (mulr_ge0 hb' (ltW hp)))
    (mulr_ge0 hNorm (exprn_ge0 _ (ler0n R 2))).
have hSub : metric_product_rectangle first second Q V `<=` \bigcup_(i in I) S i.
  move=> x [hxQ hxV].
  have [i hi hix] := hV _ hxV.
  by exists i; [exact hi|split].
have hPiece i (hi : I i) : (phi (S i) <= (C * r i ^+ j)%:E)%E.
  have /andP [hr hrp] := hR i hi.
  have hh : 0 < (2:R) * r i by rewrite mulr_gt0 // ltr0n.
  have hdp : 2 * r i <= 2 * b * p.
    by rewrite -mulrA (ler_pM2l (ltr0n R 2)).
  have hDiam := metric_ball_diameter_upper i (ltW hr).
  have eDiam : r i + r i = 2 * r i by ring.
  rewrite eDiam in hDiam.
  have h := @euclidean_cube_product_finite_cutoff_bound R 1 j X Y
    pair first second hProduct origin axis Q (2 * p) (2 * r i) (2 * b * p)
    (metric_closed_ball i (r i)) +oo%E phi hQ (mulr_ge0 (ler0n R 2) (ltW hp))
    hh hdp hDiam (leey _) hPhi.
  have eCost : euclidean_product_upper_coefficient R 1 j *
      (2 * p + 2 * b * p)^+1 *
      (hausdorff_normalisation R j * (2 * r i)^+j) = C * r i ^+ j.
    rewrite /C expr1 exprMn; ring.
  by rewrite eCost in h.
have hSum := @measure_indexed_cover R X Y phi hm _ I S hCount hSub.
apply: le_trans hSum _.
apply: le_trans (nonnegative_sum_mono hPiece) _.
have hNonnegative i (hi : I i) : (0 <= (r i ^+ j)%:E)%E.
  by rewrite lee_fin exprn_ge0 ?ltW //; exact: (andP (hR i hi)).1.
rewrite -(@nonnegative_sum_scale R Y I (fun i => (r i ^+ j)%:E)
  C hC hNonnegative).
by apply: nonnegative_sum_mono=> i hi; rewrite -EFinM.
Qed.
