(** Menne (2010), proof of Lemma 3.15(5), p. 396.
    The limsup of the normalized mass of a finite union of balls
    is at most the sum of the upper densities at the centres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities
  MeasureUP MeasureBasic MeasureFiniteUnionBound EuclideanBallVolume
  PositiveRadiusLimits PositiveRadiusLimitCongruence PositiveRadiusEventualCongruence
  FiniteRadiusMixedLimitComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [menne_3_15_finite_fibre_density]: Menne (2010),
    proof of Lemma 3.15(5), p. 396. The upper density bound for
    every centre and the lower mass bound for all small radii
    give the printed inequality. *)
Lemma menne_3_15_finite_fibre_density (R : realType) (X : metricType R)
    (I : finType) (mu : set X -> \bar R) (n : nat) (x : I -> X)
    (b : I -> R) (q d : R) :
  is_measure mu -> 0 < d ->
  (forall i, (upper_metric_density n mu (x i) <= (b i)%:E)%E) ->
  (forall t, 0 < t < d -> ((q * (euclidean_unit_ball_volume R n * t ^+ n))%:E <=
    mu (\bigcup_i metric_closed_ball (x i) t))%E) ->
  q <= \sum_i b i.
Proof.
move=> measure_mu d0 upper mass.
pose f (t : R) := if t < d then q%:E else 0%E.
pose h (i : I) := metric_ball_density n mu (x i).
have lim_f : positive_radius_upper_limit f = q%:E.
  have equal t : 0 < t < d -> f t = q%:E.
    by move=> /andP [_ td]; rewrite /f td.
  have [eq_upper _] := @positive_radius_limits_eventual_congr R f (fun _ => q%:E) d d0 equal.
  by rewrite eq_upper (@positive_radius_limits_constant R q%:E).1.
have compare t : 0 < t -> (f t <= \sum_i h i t)%E.
  move=> t0.
  have b0 := @metric_ball_density_denominator_positive R n t t0.
  pose denom := (euclidean_unit_ball_volume R n * t ^+ n)%:E.
  have denom0 : (0 < denom)%E by rewrite /denom lte_fin.
  have inv0 : (0 <= denom^-1)%E by rewrite inve_ge0 ltW.
  rewrite /f; case: (ltrP t d)=> bound.
  - have hmass := mass t (introT andP (conj t0 bound)).
    have hsum := le_trans hmass (measure_finite_union_bound
      (fun i => metric_closed_ball (x i) t) measure_mu).
    have compare := lee_wpmul2r inv0 hsum.
    rewrite /denom inver (gt_eqF b0) -EFinM -mulrA mulfV ?gt_eqF // mulr1 in compare.
    move: compare; rewrite [in leRHS]muleC ge0_sume_distrr.
    + move=> comparison; apply: le_trans comparison _.
      by apply: lee_sum=> i _; rewrite muleC /h /metric_ball_density inver (gt_eqF b0).
    + by move=> i _; exact: (@measure_nonnegative R X mu measure_mu (metric_closed_ball (x i) t)).
  - apply: sume_ge0=> i _.
    exact: mule_ge0 (measure_nonnegative measure_mu _) inv0.
have sum_bound t : 0 < t -> (f t + (\sum_(i : 'I_0) 0%E) <= \sum_i h i t)%E.
  by move=> t0; rewrite big_ord0 adde0; exact: compare t0.
have estimate := @finite_radius_mixed_limit_comparison R [the finType of 'I_0] I
  f (fun _ _ => 0%E) h b (fun _ => 0) upper (ltac:(by move=> i; case: i)) sum_bound.
by move: estimate; rewrite lim_f big_ord0 subr0 lee_fin.
Qed.
