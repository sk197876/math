(** Federer (1969), 4.5.9(5), p. 492. At an exterior-normal
    point, each phase retains the density one-half of its
    corresponding halfspace. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  EuclideanLebesgueDimensions EuclideanBallVolume MetricClosedBalls
  MeasureUP MeasureBasic MeasureRestriction MeasureSplit
  PartialFunctionUP ExtendedRealOrderTopology ExtendedRealBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds MetricDensities
  MetricDensityZero MetricDensityNumericalBounds
  GaussGreenExteriorNormal GaussGreenHalfBallDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gauss_green_phase_half_density_lower_bound]: the
    endpoint projection of Federer 4.5.9(5), p. 492, keeps at
    least half the small-ball volume. The error missing from the
    corresponding normal halfspace has density zero by 4.5.5. *)
Lemma gauss_green_phase_half_density_lower_bound (R : realType) j
    (A : set (inner_metric_space (@euclidean_inner_productP R j.+1))) a u :
  @is_gauss_green_exterior_normal R j.+1 A a u ->
  ((1/2:R)%:E <= upper_metric_density j.+1
    (measure_restrict (@euclidean_lebesgue_measure R j.+1) A) a)%E.
Proof.
move=> [hu [_ hErr]].
pose n := j.+1.
pose X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
pose L := @euclidean_lebesgue_measure R n.
pose hm := euclidean_lebesgue_is_measure R n.
pose P := @gauss_green_interior_halfspace R n a u.
pose U := measure_restrict L A.
pose V := measure_restrict L (P `\` A).
case: (leP (1/2:R)%:E (upper_metric_density n U a))=> // hD.
exfalso.
have [q [hq hQ]] := @extended_rationals_order_dense R _ _ hD.
pose t := ratr q : R.
have ht : t < 1 / 2 by move: hQ; rewrite lte_fin.
pose e := ((1/2)-t)/2 : R.
have he : 0 < e by rewrite /e divr_gt0 ?ltr0n // subr_gt0.
have [d [hd hU]] := (@positive_radius_upper_lt_iff R
  (@metric_ball_density R X n U a) t%:E).1 hq.
have hmV := measure_restrict_is_measure hm (P `\` A).
have hZ := (@metric_density_zero_iff_upper_zero R X n V a hmV).1 hErr.
have [s [hs hV]] :=
  (@metric_upper_density_zero_iff_small R X n V a hmV).1 hZ e he.
pose r := Num.min d s / 2.
have hMin : 0 < Num.min d s by rewrite lt_min hd hs.
have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have hLt : r < Num.min d s by rewrite /r; lra.
have hrd : r < d by apply: lt_le_trans hLt _; rewrite ge_min lexx.
have hrs : r < s by apply: lt_le_trans hLt _; rewrite ge_min lexx orbT.
have hVal : positive_radius_values (@metric_ball_density R X n U a) d
    (@metric_ball_density R X n U a r).
  by exists r; split; [apply/andP; split|].
have huB := @metric_ball_density_value_bound R X n U a r t hr
  (ltW (le_lt_trans (extended_real_sup_upper hVal) hU)).
have hRs : 0 < r < s by apply/andP; split.
have hvB := @metric_ball_density_value_bound R X n V a r e hr
  (hV r hRs).
pose B := @metric_closed_ball R X a r.
have hCover : (L (P `&` B) <= U B+V B)%E.
  apply: (@measure_binary_cover R X L hm (P `&` B) (A `&` B)
    ((P `\` A) `&` B)).
  move=> x [hx hB]; case: (pselect (A x))=> hA; [left|right]; by split.
have hJoin := le_trans hCover (leeD huB hvB).
have hHalfBall : L (P `&` B) = (euclidean_unit_ball_volume R n * r^+n / 2)%:E :=
  (@gauss_green_half_ball_volume R j a u hu r hr).2.
rewrite hHalfBall -EFinD lee_fin in hJoin.
pose v := euclidean_unit_ball_volume R n * r^+n.
have hAlpha : 0 < v := metric_ball_density_denominator_positive n hr.
change (is_true (v / 2 <= t * v + e * v)) in hJoin.
rewrite -mulrDl [v / 2]mulrC (ler_pM2r hAlpha) in hJoin.
rewrite /e in hJoin; lra.
Qed.
