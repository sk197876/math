(** Menne (2010), proof of 3.1, p. 379.
    Keep the orthogonal coordinates fixed while the centre of
    the local product box moves through the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric MetricClosedBalls EuclideanClosedBallCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerFixedBox.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Variables (p : X -> F k) (q : X -> F l).
Hypothesis squared_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.

Theorem menne_flat_layer_fixed_coordinate_box (U : set X) (x0 : X) :
  open U -> U x0 ->
  exists r : R, exists K : set X,
    [ /\ 0 < r, compact K, K `<=` U &
      forall x, mdist (p x0) (p x) < r -> mdist (q x0) (q x) < r -> K x ].
Proof.
move=> open_U inside_U.
have [e e0 e_U] := (proj1 (metricType_numDomainType.nbhs_mdistP x0 U))
  (open_nbhs_nbhs (conj open_U inside_U)).
pose r := e/4.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
pose K := @metric_closed_ball R X x0 (2*r).
have K_U : K `<=` U.
  move=> x hx; apply: e_U.
  apply: le_lt_trans hx _.
  have -> : 2*r = (2*e)/4 by rewrite /r; ring.
  by rewrite ltr_pdivrMr ?ltr0n // [e*4]mulrC ltr_pM2r ?ltr_nat.
exists r, K; split=> //.
- exact: euclidean_closed_metric_ball_compact.
- move=> x px qx.
  change (mdist x0 x <= 2*r).
  have nonnegative_r := ltW r0.
  have d2 : 0 <= 2*r by rewrite mulr_ge0 ?ler0n.
  rewrite -(ler_sqr (mdist_ge0 x0 x) d2) squared_distance.
  have pa : (mdist (p x0) (p x))^+2 <= r^+2.
    by rewrite (ler_sqr (mdist_ge0 (p x0) (p x)) nonnegative_r); exact: ltW px.
  have qa : (mdist (q x0) (q x))^+2 <= r^+2.
    by rewrite (ler_sqr (mdist_ge0 (q x0) (q x)) nonnegative_r); exact: ltW qx.
  apply: le_trans (lerD pa qa) _.
  have -> : r^+2+r^+2 = 2*r^+2 by ring.
  have -> : (2*r)^+2 = 4*r^+2 by ring.
  have coefficients : (2:R) <= 4 by rewrite ler_nat.
  exact (@ler_wpM2r R (r^+2) (sqr_ge0 r) 2 4 coefficients).
Qed.

End FlatLayerFixedBox.
