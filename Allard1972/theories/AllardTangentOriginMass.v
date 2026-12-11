(** Allard (1972), use of 3.4(2) in 5.5(1), p. 451.
    The open balls of a tangent varifold have the same
    normalised mass as its closed balls. Positive density
    of the original varifold puts the origin in the
    support of the tangent weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume PartialFunctionUP MeasureUP
  MeasureBasic MeasureSupportUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardVarifoldBlowup AllardVarifoldTangents
  AllardMonotonicityLemma AllardMetricDensityRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentOriginMass.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation B := (@metric_open_ball R X (0 : X)).
Local Notation C := (@metric_closed_ball R X (0 : X)).
Variables (V W : set GB -> \bar R) (a : X) (d : R).
Local Notation mu := (varifold_weight W).

Theorem allard_3_4_2_open_origin_mass :
  is_varifold V -> varifold_tangents V a W ->
  partial_function_graph (metric_density k (varifold_weight V)) a d%:E ->
  0 < d -> (forall r, 0 < r -> mu (B r) = (d*alpha*r^+k)%:E) /\
  measure_support mu (0:X).
Proof.
move=> is_V tangent density d0.
have [is_W _] := (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have [measure_mu _] := allard_3_1 is_W.
have alpha0 := (euclidean_unit_ball_volumeE R k).2.
have density_norm := (@allard_density_graph_inner_norm R n k a (varifold_weight V) d%:E).2 density.
have closed_value r : 0 < r -> mu (C r) = (d*alpha*r^+k)%:E.
  by move=> r0; rewrite -mulrA; exact: (@allard_3_4_2 R n k V W a d r is_V density_norm tangent r0).
have open_value r : 0 < r -> mu (B r) = (d*alpha*r^+k)%:E.
  move=> r0.
  have upper : (mu (B r) <= (d*alpha*r^+k)%:E)%E.
    have included : B r `<=` C r by move=> x hx; exact: ltW hx.
    by rewrite -(closed_value r r0); exact: (@measure_mono R X mu measure_mu (B r) (C r) included).
  have finite : mu (B r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: le_lt_trans upper (ltry _).
  have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have half_lt : r/2 < r.
    by rewrite ltr_pdivrMr ?ltr0n // -[r in ltLHS]mulr1 ltr_pM2l ?ltr1n.
  have small s : r/2 <= s -> s < r -> d*alpha*s^+k <= fine (mu (B r)).
    move=> hs sr.
    have contains : C s `<=` B r by move=> x hx; exact: le_lt_trans hx sr.
    have compare := measure_mono measure_mu contains.
    by rewrite closed_value ?(lt_le_trans half0 hs) // -(fineK finite) lee_fin in compare.
  have lower := @allard_power_left_limit R (d*alpha) (fine (mu (B r))) (r/2) r k
    (mulr_ge0 (ltW d0) (ltW alpha0)) half0 half_lt small.
  apply/le_anti/andP; split; first exact: upper.
  by rewrite -(fineK finite) lee_fin.
split; first exact: open_value.
apply/(measure_support_neighborhood_law (measure_support_specification mu) (0:X)).
move=> G open_G origin_G.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP (0:X) G).1
  (open_nbhs_nbhs (conj open_G origin_G)).
have B_G : B r `<=` G := small.
have positive : (0 < mu G)%E.
  apply: lt_le_trans (@measure_mono R X mu measure_mu (B r) G B_G).
  by rewrite open_value // lte_fin !mulr_gt0 ?exprn_gt0.
by move=> zero; rewrite zero ltxx in positive.
Qed.

End TangentOriginMass.
