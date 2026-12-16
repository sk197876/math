(** Menne (2010), proof of 3.1, p. 379.
    Compact rectangle masses determine the density
    in the interior of a coordinate rectangle. A
    closed ball lies between the central slice and
    the product of the two closed coordinate balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume EuclideanClosedBallCompact MetricClosedBalls
  MeasureUP MeasureBasic RadonMeasureUP MetricDensities PartialFunctionUP ProperMapUP
  RadonProperPushforward MeasurePushforward EuclideanAdditiveGroup FiniteNormEquivalence FiniteCoordinates.
From Menne2010 Require Import LayerProductDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LayerRadonTopology.
Variables (R : realType) (k : nat).
Local Notation P := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space P).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm P)).

Lemma menne_flat_layer_radon_coordinates (nu : set X -> \bar R) :
  is_measure nu -> (@is_radon_measure R X nu <-> @is_radon_measure R Y nu).
Proof.
move=> measure_nu.
have transfer (T U : metricType R) (h : T -> U) (g : U -> T) (mu : set T -> \bar R) :
    cancel h g -> cancel g h -> continuous h -> continuous g ->
    locally_compact (@setT U) -> is_measure mu -> is_radon_measure mu ->
    is_radon_measure (measure_pushforward h mu).
  move=> hg gh ch cg local_U hm hr.
  apply: (@proper_continuous_radon_pushforward R T U mu hm hr h (@metric_hausdorff R U) local_U ch).
  move=> C compact_C.
  have -> : h @^-1` C = g @` C.
    apply/seteqP; split=> x.
    - by move=> hx; exists (h x); rewrite ?hg.
    - by move=> [y hy <-]; change (C (h (g y))); rewrite gh.
  exact: continuous_compact (continuous_subspaceT cg) compact_C.
have xy := @euclidean_distribution_inner_to_norm R k.
have yx := @euclidean_distribution_norm_to_inner R k.
have local_Y := @finite_norm_locally_compact R (R_n R k) k (@coordinate_basis R k) (@coordinate_basisP R k)
  (inner_norm P) (inner_norm_real_norm P).
split.
- move=> hr.
  exact (@transfer X Y (fun x : X => x) (fun x : Y => x) nu (fun _ => erefl) (fun _ => erefl)
    xy yx local_Y measure_nu hr).
- move=> hr.
  exact (@transfer Y X (fun x : Y => x) (fun x : X => x) nu (fun _ => erefl) (fun _ => erefl)
    yx xy (@euclidean_locally_compact R k) measure_nu hr).
Qed.

End LayerRadonTopology.

Section FlatLayerRectangleDensity.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation Y := (inner_metric_space (P l)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (nu : set (F l) -> \bar R).
Variables (p : X -> F k) (q : X -> F l) (A : set (F k)) (B : set (F l)).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Hypothesis squared_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.
Hypothesis rectangles : forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
  mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E.

Theorem menne_flat_layer_rectangle_density (z : X) :
  open A -> open B -> A (p z) -> B (q z) ->
  partial_function_graph (metric_density k mu) z (nu [set q z]).
Proof.
move=> open_A open_B pz_A qz_B.
have radon_Y : @is_radon_measure R Y nu := (menne_flat_layer_radon_coordinates measure_nu).2 radon_nu.
have [a a0 in_A] := (proj1 (metricType_numDomainType.nbhs_mdistP (p z) A)) (open_nbhs_nbhs (conj open_A pz_A)).
have [b b0 in_B] := (proj1 (metricType_numDomainType.nbhs_mdistP (q z) B)) (open_nbhs_nbhs (conj open_B qz_B)).
pose d := Num.min a b.
have d0 : 0 < d by rewrite /d lt_min a0 b0.
apply: (@menne_layer_density_from_ball_bounds R k l nu mu measure_nu radon_Y z (q z) d d0).
move=> r r0 r_d.
have /andP [r_a r_b] : (r < a) && (r < b) by move: r_d; rewrite /d lt_min.
pose Kp := @metric_closed_ball R (F k) (p z) r.
pose Kq := @metric_closed_ball R (F l) (q z) r.
pose Kz := @metric_closed_ball R X z r.
have compact_ball j (x : F j) : compact (@metric_closed_ball R (F j) x r).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R j))
    (@euclidean_closed_metric_ball_compact R j x r).
  have same : (fun y : inner_metric_space (P j) => (y : F j)) @`
      (@metric_closed_ball R (inner_metric_space (P j)) x r) = @metric_closed_ball R (F j) x r.
    by apply/seteqP; split=> y; [move=> [u hu <-]; exact: hu | move=> hy; exists y].
  by rewrite same in h.
have Kp_A : Kp `<=` A by move=> x hx; apply: in_A; exact: le_lt_trans hx r_a.
have Kq_B : Kq `<=` B by move=> x hx; apply: in_B; exact: le_lt_trans hx r_b.
have singleton_B : [set q z] `<=` B by move=> x ->.
have low : (p @^-1` Kp) `&` (q @^-1` [set q z]) `<=` Kz.
  move=> x [hp hq].
  change (q x = q z) in hq.
  change (mdist z x <= r).
  rewrite -(ler_sqr (mdist_ge0 z x) (ltW r0)) (squared_distance z x) hq mdistxx expr0n // addr0.
  by rewrite (ler_sqr (mdist_ge0 (p z) (p x)) (ltW r0)).
have high : Kz `<=` (p @^-1` Kp) `&` (q @^-1` Kq).
  move=> x hx.
  have bound : (mdist z x)^+2 <= r^+2.
    by rewrite (ler_sqr (mdist_ge0 z x) (ltW r0)).
  rewrite (squared_distance z x) in bound.
  split.
  - change (mdist (p z) (p x) <= r).
    rewrite -(ler_sqr (mdist_ge0 (p z) (p x)) (ltW r0)).
    by apply: le_trans _ bound; rewrite lerDl sqr_ge0.
  - change (mdist (q z) (q x) <= r).
    rewrite -(ler_sqr (mdist_ge0 (q z) (q x)) (ltW r0)).
    by apply: le_trans _ bound; rewrite lerDr sqr_ge0.
have lower := measure_mono measure_mu low.
have upper := measure_mono measure_mu high.
have volume_Kp : L Kp = (euclidean_unit_ball_volume R k*r^+k)%:E.
  exact: (@euclidean_closed_ball_normalized_volume R k (p z) r (ltW r0)).
rewrite (@rectangles Kp [set q z] (compact_ball _ _) (@compact_set1 (F l) (q z)) Kp_A singleton_B) volume_Kp in lower.
rewrite (@rectangles Kp Kq (compact_ball _ _) (compact_ball _ _) Kp_A Kq_B) volume_Kp in upper.
by apply/andP; split.
Qed.

End FlatLayerRectangleDensity.
