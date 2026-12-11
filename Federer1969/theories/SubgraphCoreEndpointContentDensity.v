(** Federer (1969), 4.5.9(5), pp. 491–493. The endpoint set can
    be tested with Hausdorff content at small balls. A bound by
    enlarged-ball boundary variation transfers positive density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostBasic
  MetricClosedBalls FinitePositiveBallCover EuclideanBallDiameter
  MetricDiameter HausdorffMeasure HausdorffDiameterCost HausdorffLengthUP
  HausdorffSubcriticalMetricDensity HausdorffCutoffFiniteCover
  MetricScaleEnvelopeUP MetricScaleEnvelope MetricScaleCutoffCost
  MetricDensities MetricDensityZero
  MetricDensityNumericalBounds ExtendedRealOrderTopology EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_compact_subset_finite_hausdorff_scale]:
    bounded localizations of the endpoint set satisfy the finite
    positive-cutoff hypotheses in 2.10.19(2), as used on p. 491. *)
Lemma subgraph_core_compact_subset_finite_hausdorff_scale (R : realType)
    (X : metricType R) (a : X) m (D K : set X) (d : \bar R) :
  compact K -> D `<=` K -> (0 < d)%E -> (hausdorff_scale_measure m d D < +oo)%E.
Proof.
move=> hK hD hd.
have [q [hq hqd]] := @extended_rationals_order_dense R 0%E d hd.
pose t := ratr q / 2 : R.
have hq0 : 0 < (ratr q : R) by move: hq; rewrite lte_fin.
have ht : 0 < t by rewrite /t divr_gt0 // ltr0n.
have [N [p [_ hCover]]] := @finite_positive_ball_cover R X a K (fun _ => t) hK
  (fun _ _ => ht).
pose S (i : 'I_N) := metric_closed_ball (p i) t.
have hSub : D `<=` \bigcup_i S i.
  move=> x hx; have [i hi hix] := hCover _ (hD _ hx).
  by exists (Ordinal hi); [|exact: ltW hix ].
have hqSum : t+t = (ratr q : R) := esym (splitr (ratr q : R)).
have hCut : ((t+t)%:E <= d)%E by rewrite hqSum; exact: ltW hqd.
have hPhi : @is_metric_scale_envelope R X (@nonempty_metric_sets R X)
    (fun z => val z) (fun z => hausdorff_diameter_cost m (val z)) d
    (hausdorff_scale_measure m d).
  exact: (@metric_scale_envelope_specification R X _ _ _ d).
have hBound := @hausdorff_cutoff_finite_equal_diameter_cover R X
  [the finType of 'I_N] m d (hausdorff_scale_measure m d) D S (t+t)
  hPhi (addr_ge0 (ltW ht) (ltW ht)) hCut
  (fun i => metric_ball_diameter_upper (p i) (ltW ht)) hSub.
exact: le_lt_trans hBound (ltry _).
Qed.

(** Source for [subgraph_core_endpoint_content_null_away]: the
    endpoint points of zero upper content density form a Hausdorff
    null set within any compact localization, in 4.5.9(5), p. 491. *)
Lemma subgraph_core_endpoint_content_null_away (R : realType)
    (X : metricType R) (a : X) m (D K : set X) :
  compact K -> D `<=` K ->
  hausdorff_measure m [set x : X | D x /\
    upper_metric_density m (measure_restrict (hausdorff_scale_measure m +oo) D)
      x = 0%E] = 0%E.
Proof.
move=> hK hD.
have hFinite d hd := @subgraph_core_compact_subset_finite_hausdorff_scale
  R X a m D K d hK hD hd.
have h := @federer_2_10_19_2 R X m D hFinite.
eapply (@measure_null_subset R X _ (@hausdorff_measure_is_measure R X m));
  last exact h.
move=> x [hx e]; split; first exact hx.
by rewrite e lte_fin invr_gt0 exprn_gt0 // ltr0n.
Qed.

(** Source for [subgraph_core_zero_density_of_ball_comparison_slack]:
    the positive-density implication on p. 493. A radius choice
    with an error of order r^(m+1) gives the same implication. *)
Lemma subgraph_core_zero_density_of_ball_comparison_slack (R : realType)
    (X : metricType R) m (phi mu : set X -> \bar R) (a : X) (c k : R) :
  is_measure phi -> is_measure mu -> 0 < c -> 0 < k ->
  (forall r : R, 0 < r ->
    (phi (metric_closed_ball a r) <= c%:E *
      (mu (metric_closed_ball a (k * r)) + (r^+m.+1)%:E))%E) ->
  upper_metric_density m mu a = 0%E -> upper_metric_density m phi a = 0%E.
Proof.
move=> hp hm hc hk hBound hZero.
apply: (@metric_upper_density_zero_iff_small R X m phi a hp).2=> e he.
pose alpha := euclidean_unit_ball_volume R m.
have hAlpha : 0 < alpha := (euclidean_unit_ball_volumeE R m).2.
pose eps := e / (2 * c * k^+m).
pose dCut := (e * alpha) / (2 * c).
have hEps : 0 < eps by rewrite /eps divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n.
have hCut : 0 < dCut by rewrite /dCut divr_gt0 ?mulr_gt0 ?ltr0n.
have [d [hd hSmall]] :=
  (@metric_upper_density_zero_iff_small R X m mu a hm).1 hZero eps hEps.
exists (Num.min (d / k) dCut); split.
- by rewrite lt_min divr_gt0 ?hd ?hk.
move=> r /andP [hr hR].
move: hR; rewrite lt_min=> /andP [hrd hrCut].
have hKR : 0 < k * r := mulr_gt0 hk hr.
have hNear : 0 < k * r < d.
  apply/andP; split; first exact hKR.
  by move: hrd; rewrite ltr_pdivlMr // mulrC.
have hMu := @metric_ball_density_value_bound R X m mu a (k * r) eps
  hKR (hSmall (k * r) hNear).
have hcE : (0 <= c%:E)%E by rewrite lee_fin ltW.
have hU := le_trans (hBound r hr)
  (lee_wpmul2l hcE (leeD hMu (lexx ((r^+m.+1)%R%:E)))).
rewrite -EFinD -EFinM in hU.
have hReal : c * (eps * (alpha * (k * r)^+m) + r^+m.+1) <=
    e * (alpha * r^+m).
  rewrite exprMn [r^+m.+1]exprS.
  have eCost : c * (eps * (alpha * (k^+m * r^+m)) + r * r^+m) =
      (e * alpha / 2 + c * r) * r^+m.
    rewrite /eps; field.
    by rewrite ?mulf_neq0 ?expf_neq0 ?gt_eqF ?pnatr_eq0.
  rewrite eCost [e * (alpha * r^+m)]mulrA.
  apply: (@ler_wpM2r R (r^+m) (exprn_ge0 m (ltW hr))) _.
  have hC : c * r <= e * alpha / 2.
    have h := @ler_wpM2l R c (ltW hc) _ _ (ltW hrCut).
    have ec : c * dCut = e * alpha / 2.
      rewrite /dCut; field; by rewrite ?mulf_neq0 ?gt_eqF ?pnatr_eq0.
    by rewrite ec in h.
  lra.
have hRealE : ((c * (eps * (alpha * (k * r)^+m) + r^+m.+1))%R%:E <=
    (e * (alpha * r^+m))%R%:E)%E by rewrite lee_fin.
have hDen : 0 < alpha * r^+m := metric_ball_density_denominator_positive m hr.
rewrite /metric_ball_density inver (gt_eqF hDen)
  (lee_pdivrMr _ _ hDen) -EFinM.
exact: le_trans hU hRealE.
Qed.

(** Source for [subgraph_core_zero_density_of_ball_comparison]: the
    positive-density implication L subset M in Federer 4.5.9(5),
    p. 493. Either measure may be an outer measure and a constant
    enlargement of the balls is allowed. *)
Lemma subgraph_core_zero_density_of_ball_comparison (R : realType)
    (X : metricType R) m (phi mu : set X -> \bar R) (a : X) (c k : R) :
  is_measure phi -> is_measure mu -> 0 < c -> 0 < k ->
  (forall r : R, 0 < r ->
    (phi (metric_closed_ball a r) <=
      c%:E * mu (metric_closed_ball a (k*r)))%E) ->
  upper_metric_density m mu a = 0%E -> upper_metric_density m phi a = 0%E.
Proof.
move=> hp hm hc hk hBound.
apply: (@subgraph_core_zero_density_of_ball_comparison_slack R X m
  phi mu a c k hp hm hc hk) => r hr.
have hcE : (0 <= c%:E)%E by rewrite lee_fin ltW.
have hrE : (0 <= (r^+m.+1)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
exact: le_trans (hBound r hr) (lee_wpmul2l hcE (leeDl _ hrE)).
Qed.
