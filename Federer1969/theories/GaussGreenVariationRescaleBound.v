(** Federer (1969), 4.5.6, pp. 478–479. Finite upper boundary
    density gives uniform variation bounds on fixed compact balls
    for sufficiently large blow-up factors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import MeasureUP MetricClosedBalls MetricDensities
  MetricDensityNumericalBounds PositiveRadiusLimits PositiveRadiusLimitBounds
  ExtendedSupremumUP ExtendedRealBounds EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gauss_green_rescaled_ball_variation_bound]: the mass
    bound at a point of finite density used to compactify the
    characteristic blow-ups in Federer 4.5.6, p. 479. *)
Lemma gauss_green_rescaled_ball_variation_bound (R : realType)
    (X : metricType R) j (mu : set X -> \bar R) (a : X) (s : R) :
  is_measure mu -> 0 < s -> (upper_metric_density j mu a < +oo)%E ->
  exists d c : R, (0 < d /\ 0 < c) /\ forall r : R, d < r ->
    ((r ^+ j)%:E * mu (metric_closed_ball a (s/r)) <= c%:E)%E.
Proof.
move=> hm hs hUpper.
pose theta := upper_metric_density j mu a.
have hTheta := (@metric_densities_nonnegative R X j mu a hm).2.
have hFin : theta \is a fin_num by rewrite (ge0_fin_numE hTheta).
pose t := fine theta + 1.
have ht : 0 < t by rewrite /t; apply: ltr_wpDl; [|exact ltr01];
  by rewrite -lee_fin fineK.
have hStrict : (theta < t%:E)%E by rewrite -[theta]fineK // lte_fin /t ltrDl.
have [b [hb hSmall]] := (@positive_radius_upper_lt_iff R
  (metric_ball_density j mu a) t%:E).1 hStrict.
pose d := s/b.
pose c := t * (euclidean_unit_ball_volume R j * s ^+ j).
have hd : 0 < d by rewrite /d divr_gt0.
have hc : 0 < c.
  exact: mulr_gt0 ht (metric_ball_density_denominator_positive j hs).
exists d, c; split; first by split.
move=> r hr; have hr0 := lt_trans hd hr.
have hPos : 0 < s/r by rewrite divr_gt0.
have hR : s/r < b.
  have h : s < r*b by move: hr; rewrite /d ltr_pdivrMr.
  by rewrite ltr_pdivrMr // mulrC.
have hval : positive_radius_values (metric_ball_density j mu a) b
    (metric_ball_density j mu a (s/r)).
  by exists (s/r); split; [apply/andP; split|].
have hBound := ltW (le_lt_trans (extended_real_sup_upper hval) hSmall).
have hMass := @metric_ball_density_value_bound R X j mu a (s/r) t hPos hBound.
have hPow : (0 <= (r ^+ j)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
apply: le_trans (lee_wpmul2l hPow hMass) _.
rewrite -EFinM lee_fin /c exprMn exprVn.
have e : r ^+ j * (t * (euclidean_unit_ball_volume R j * (s ^+ j * (r ^+
  j)^-1))) = c.
  have hrn : r ^+ j != 0 by rewrite (gt_eqF (exprn_gt0 j hr0)).
  rewrite /c [r^+j * (t * _)]mulrCA [r^+j * (euclidean_unit_ball_volume R j *
    _)]mulrCA.
  by rewrite [r^+j * (s^+j * _)]mulrCA mulfV // mulr1.
by rewrite e.
Qed.
