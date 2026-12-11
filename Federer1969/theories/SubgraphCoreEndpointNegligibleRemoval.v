(** Federer (1969), 4.5.9(5), p. 492. Removing a set of zero
    density from a one-sided height band preserves its upper
    density in the projected endpoint set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureSplit MetricClosedBalls MetricDensities MetricDensityZero
  MetricDensityNumericalBounds PositiveRadiusLimits PositiveRadiusLimitBounds
  ExtendedRealOrderTopology ExtendedRealBounds EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_endpoint_upper_density_removal]:
    the one-sided half-volume estimates in Federer 4.5.9(5), p. 492,
    persist after deleting the volume-negligible wrong thresholds. *)
Lemma subgraph_core_endpoint_upper_density_removal (R : realType)
    (X : metricType R) j (mu : set X -> \bar R) (V P N : set X) (a : X) d :
  is_measure mu -> 0 < d -> (V `&` metric_closed_ball a d) `<=` P `|` N ->
  upper_metric_density j (measure_restrict mu N) a = 0%E ->
  (upper_metric_density j (measure_restrict mu V) a <=
    upper_metric_density j (measure_restrict mu P) a)%E.
Proof.
move=> hm hd hCover hNull.
pose W := measure_restrict mu V.
pose U := measure_restrict mu P.
pose Z := measure_restrict mu N.
have hZ := measure_restrict_is_measure hm N.
rewrite leNgt; apply/negP=> hRev.
have [c [hc hcv]] := @extended_rationals_order_dense R _ _ hRev.
have [q [hq hqc]] := @extended_rationals_order_dense R _ _ hc.
pose e := (ratr c : R) - ratr q.
have he : 0 < e by rewrite /e subr_gt0; move: hqc; rewrite lte_fin.
have [s [hs hU]] := (@positive_radius_upper_lt_iff R
  (@metric_ball_density R X j U a) (ratr q : R)%:E).1 hq.
have [t [ht hT]] :=
  (@metric_upper_density_zero_iff_small R X j Z a hZ).1 hNull e he.
pose b := Num.min d (Num.min s t).
have hb : 0 < b by rewrite /b !lt_min hd hs ht.
have hSmall r : 0 < r < b ->
    (metric_ball_density j W a r <= (ratr c : R)%:E)%E.
  move=> /andP [hr hR].
  move: hR; rewrite /b !lt_min=> /andP [hrd /andP [hrs hrt]].
  pose B := metric_closed_ball a r.
  have hB : B `<=` metric_closed_ball a d.
    by move=> x hx; exact: le_trans hx (ltW hrd).
  have hSome : positive_radius_values (@metric_ball_density R X j U a) s
      (metric_ball_density j U a r).
    by exists r; split; first by apply/andP; split.
  have hBdU := @metric_ball_density_value_bound R X j U a r (ratr q) hr
    (ltW (le_lt_trans (extended_real_sup_upper hSome) hU)).
  have hrT : 0 < r < t by apply/andP; split.
  have hBdZ := @metric_ball_density_value_bound R X j Z a r e hr (hT r hrT).
  have hV : (W B <= U B + Z B)%E.
    apply: (@measure_binary_cover R X mu hm (V `&` B) (P `&` B) (N `&` B)).
    move=> x [hx hxB].
    have [hP|hN] := hCover _ (conj hx (hB _ hxB)); [left|right]; by split.
  have h := le_trans hV (leeD hBdU hBdZ).
  have eSum : (ratr q : R) + e = ratr c by rewrite /e addrC subrK.
  rewrite -EFinD -mulrDl eSum in h.
  by rewrite /metric_ball_density inver
    (gt_eqF (metric_ball_density_denominator_positive j hr))
    (lee_pdivrMr _ _ (metric_ball_density_denominator_positive j hr)) -EFinM.
have hc' := positive_radius_upper_eventual_bound hb hSmall.
by move: hcv; rewrite /upper_metric_density ltNge hc'.
Qed.
