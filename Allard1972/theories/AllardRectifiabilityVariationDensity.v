(** Allard (1972), proof of 5.5(1), p. 451.
    Finite k-density of the weight and a finite limiting
    variation-to-weight ratio imply zero (k-1)-density of the
    variation. This is the hypothesis of 4.12(2) for the tangent
    varifold to be stationary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra ring.
From Federer Require Import MetricClosedBalls EuclideanBallVolume MetricDensities
  MeasureUP MeasureBasic ExtendedRealBounds PositiveRadiusLimits PositiveRadiusFiniteApproximation.
From Allard Require Import AllardDensityExistence AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityVariationDensity.
Variables (R : realType) (X : metricType R) (k : nat) (mu nu : set X -> \bar R) (a : X).
Local Notation B := (@metric_closed_ball R X a).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation alpha' := (euclidean_unit_ball_volume R k.+1).

Theorem allard_5_5_variation_density_zero (d q : R) :
  is_measure mu -> is_measure nu -> 0 <= d -> 0 <= q ->
  (upper_metric_density k.+1 mu a <= d%:E)%E ->
  (positive_radius_upper_limit (fun s => (nu (B s) / mu (B s))%E) <= q%:E)%E ->
  upper_metric_density k nu a = 0%E.
Proof.
move=> measure_mu measure_nu d0 q0 weight_bound ratio_bound.
have [e [e0 all_weight]] := positive_radius_upper_finite_approximation weight_bound ltr01.
have [f [f0 all_ratio]] := positive_radius_upper_finite_approximation ratio_bound ltr01.
pose D := Num.min e f.
have D0 : 0 < D by rewrite /D lt_min e0 f0.
pose A := (q+1) * (d+1) * (alpha'/alpha).
have alpha0 := (euclidean_unit_ball_volumeE R k).2.
have alpha0' := (euclidean_unit_ball_volumeE R k.+1).2.
have q1 : 0 < q+1 by lra.
have d1 : 0 < d+1 by lra.
have apos : 0 < alpha'/alpha by rewrite divr_gt0.
have A0 : 0 < A := mulr_gt0 (mulr_gt0 q1 d1) apos.
have eta_estimate r : 0 < r < D -> (metric_ball_density k nu a r <= (A*r)%:E)%E.
  move=> /andP [r0 small].
  move: small; rewrite /D lt_min=> /andP [re rf].
  have qr := all_ratio r (andb_true_intro (conj r0 rf)).
  have wr := all_weight r (andb_true_intro (conj r0 re)).
  have denom0 := metric_ball_density_denominator_positive k.+1 r0.
  rewrite /metric_ball_density inver (gt_eqF denom0) (lee_pdivrMr _ _ denom0) -EFinM in wr.
  have finite : mu (B r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)); exact: le_lt_trans wr (ltry _).
  have eta_le := allard_ratio_le (measure_nonnegative measure_nu _) (measure_nonnegative measure_mu _) finite qr.
  have qplus0 : (0 <= (q+1)%:E)%E by rewrite lee_fin addr_ge0 ?ler01.
  have le1 := le_trans eta_le (lee_wpmul2l qplus0 wr).
  have div0 := metric_ball_density_denominator_positive k r0.
  rewrite /metric_ball_density inver (gt_eqF div0) (lee_pdivrMr _ _ div0).
  rewrite -!EFinM in le1 *.
  apply: le_trans le1 _; rewrite lee_fin.
  have equal : (q+1)*((d+1)*(alpha'*r^+k.+1)) = A*r*(alpha*r^+k).
    rewrite /A exprSr.
    have alpha_ne : alpha != 0 by rewrite gt_eqF.
    have rearrange : (q+1)*(d+1)*(alpha'/alpha)*r*(alpha*r^+k) =
        (q+1)*(d+1)*((alpha'/alpha)*alpha)*(r*r^+k) by ring.
    rewrite rearrange divfK //; ring.
  by rewrite equal.
apply/le_anti/andP; split.
- apply: ereal_ge_real_approx=> b b0.
  have bpos : 0 < b by move: b0; rewrite lte_fin.
  pose delta := Num.min D (b/A).
  have delta0 : 0 < delta by rewrite /delta lt_min D0 divr_gt0.
  apply: le_trans (positive_radius_upper_le_level (metric_ball_density k nu a) delta0) _.
  apply: extended_real_sup_least=> _ [r [/andP [r0 below] ->]].
  move: below; rewrite /delta lt_min=> /andP [rD rb].
  apply: le_trans (eta_estimate r (andb_true_intro (conj r0 rD))) _.
  by rewrite lee_fin; apply: ltW; move: rb; rewrite ltr_pdivlMr // (mulrC r A).
- rewrite /upper_metric_density /positive_radius_upper_limit.
  apply: extended_real_inf_greatest=> _ [s [s0 ->]].
  have s2 : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
  have hs : s/2 < s by lra.
  apply: (@le_trans _ _ (metric_ball_density k nu a (s/2))).
  - have pos := metric_ball_density_denominator_positive k s2.
    rewrite /metric_ball_density inver (gt_eqF pos).
    apply: mule_ge0; first exact: measure_nonnegative.
    by rewrite lee_fin invr_ge0 ltW.
  - apply: extended_real_sup_upper; exists (s/2); split=> //.
    by rewrite s2 hs.
Qed.

End RectifiabilityVariationDensity.
