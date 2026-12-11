(** Federer (1969), 4.5.9 (3), p. 494. The covers supplied by
    4.5.4 with arbitrarily small sums of positive powers of their
    radii imply that the covered set is Hausdorff null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls MetricDiameterUP MetricDiameter
  HausdorffMeasureUP HausdorffMeasure HausdorffDiameterCost
  HausdorffPowerCostLaws HausdorffRadiusCost HausdorffSphericalComparison
  EuclideanBallVolume CaratheodoryLimitUP CaratheodoryBorelRegular
  CaratheodoryZeroDensityLimit MetricScaleIndexedCover
  NonnegativeSum NonnegativeSumScale MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_coarea_tail_small_ball_covers_null]:
    the passage from the countable covers of 4.5.4 to zero Hausdorff
    measure in the proof of Federer 4.5.9 (3), p. 494. *)
Lemma subgraph_core_coarea_tail_small_ball_covers_null (R : realType)
    (X : metricType R) (m : nat) (A : set X) :
  (forall e : R, 0 < e -> exists (S : set X) (r : X -> R),
    countable S /\ (forall x, S x -> 0 < r x) /\
    A `<=` \bigcup_(x in S) metric_closed_ball x (r x) /\
    (nonnegative_sum S (fun x => ((r x)^+m)%:E) < e%:E)%E) ->
  @hausdorff_measure R X m A = 0%E.
Proof.
move=> hCovers.
apply/eqP; rewrite eq_le (measure_nonnegative
  (@hausdorff_measure_is_measure R X m)) andbT.
apply: le_trans (@hausdorff_measure_le_spherical_measure R X m A) _.
apply: (caratheodory_limit_least
  (@spherical_measure_specification R X m))=> delta nu hDelta hEnvelope.
rewrite leNgt; apply/negP=> hNu.
have [k hk] := reciprocal_metric_cutoffs_cofinal hDelta.
have [j hj] := positive_extended_reciprocal_below hNu.
pose q : R := (k.+1%:R)^-1 / 2.
pose z : R := (j.+1%:R)^-1.
pose a := euclidean_unit_ball_volume R m.
have hq : 0 < q by rewrite /q divr_gt0 ?invr_gt0 ?ltr0n.
have hz : 0 < z by rewrite /z invr_gt0 ltr0n.
have ha : 0 < a := (euclidean_unit_ball_volumeE R m).2.
pose e := Num.min (q^+m) (z / a).
have he : 0 < e by rewrite /e lt_min exprn_gt0 // divr_gt0.
have [S [r [hCount [hPos [hCov hSmall]]]]] := hCovers e he.
pose rr x := if pselect (S x) then r x else 1.
have hrr x : 0 < rr x.
  rewrite /rr; case: pselect=> hx; [exact: hPos x hx | exact: ltr01].
have eR x : S x -> rr x = r x.
  by move=> hx; rewrite /rr; case: pselect.
have hLimit x : S x -> r x <= q.
  move=> hx; rewrite leNgt; apply/negP=> hLarge.
  have hr := @nonnegative_sum_term R X S (fun y => ((r y)^+m)%:E) x hx.
  have hP : ((q^+m)%:E <= ((r x)^+m)%:E)%E.
    rewrite lee_fin; apply: lerXn2r; rewrite ?nnegrE.
    - exact: ltW hq.
    - exact: ltW (hPos x hx).
    exact: ltW hLarge.
  have hMin : (e%:E <= (q^+m)%:E)%E by rewrite lee_fin /e ge_min lexx.
  by have := lt_le_trans (le_lt_trans (le_trans hP hr) hSmall) hMin;
    rewrite ltxx.
pose u (x : X) : @positive_closed_metric_balls R X :=
  Sub (metric_closed_ball x (rr x))
    (mem_set (@positive_closed_ball_satisfies_laws R X x (rr x) (hrr x))).
have hDiam x : S x ->
    (extended_metric_diameter (val (u x)) <= (r x + r x)%:E)%E.
  move=> hx; rewrite /u /= eR //.
  apply: (metric_diameter_least (extended_metric_diameter_specification _)).
  - by rewrite lee_fin; exact: addr_ge0 (ltW (hPos x hx)) (ltW (hPos x hx)).
  by move=> y w hy hw; rewrite lee_fin;
    exact: metric_closed_ball_diameter_bound hy hw.
have hDiamDelta x : S x -> (extended_metric_diameter (val (u x)) <= delta)%E.
  move=> hx; apply: le_trans (hDiam x hx) _.
  apply: le_trans _ hk; rewrite lee_fin -/q.
  have eq : q + q = (k.+1%:R : R)^-1 by rewrite /q -splitr.
  rewrite -eq; exact: lerD (hLimit x hx) (hLimit x hx).
have hCover : A `<=` \bigcup_(x in S) val (u x).
  move=> x hx; have [y hy hxy] := hCov x hx.
  by exists y=> //; rewrite /u /= (eR y hy).
have hCost x : S x ->
    (hausdorff_diameter_cost m (val (u x)) <= a%:E * ((r x)^+m)%:E)%E.
  move=> hx.
  have hD := metric_diameter_nonnegative
    (extended_metric_diameter_specification (val (u x))).
  apply: le_trans (@hausdorff_power_cost_monotone R m _ _ hD (hDiam x hx)) _.
  by rewrite /hausdorff_power_cost -EFin_expe -EFinM
    hausdorff_doubled_radius_normalisation EFinM.
have hUpper := @metric_scale_envelope_indexed_cover R X _ X (fun j => val j)
  (fun j => hausdorff_diameter_cost m (val j)) delta nu hEnvelope A S u hCount
  (fun x _ => hausdorff_diameter_cost_nonnegative m (val (u x)))
  hDiamDelta hCover.
have hRpow x : S x -> (0 <= ((r x)^+m)%:E)%E.
  by move=> hx; rewrite lee_fin exprn_ge0 ?ltW ?hPos.
have hUpper' := le_trans hUpper (nonnegative_sum_mono hCost).
rewrite (nonnegative_sum_scale (ltW ha) hRpow) in hUpper'.
have hSummed : (nonnegative_sum S (fun x => ((r x)^+m)%:E) < (z / a)%:E)%E.
  apply: lt_le_trans hSmall _; by rewrite lee_fin /e ge_min lexx orbT.
have hZ : (a%:E * (z / a)%:E = z%:E)%E.
  by rewrite -EFinM mulrC (mulfVK (lt0r_neq0 ha)).
have hStrict : (nu A < z%:E)%E.
  apply: le_lt_trans hUpper' _.
  by rewrite -hZ lte_pmul2l ?fin_numE ?lte_fin.
by have := lt_trans hStrict hj; rewrite ltxx.
Qed.
