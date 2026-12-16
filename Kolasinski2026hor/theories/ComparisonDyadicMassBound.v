(** Kolasiński, Lemma 10.13(1). The finite upper density yields the
    small-radius mass bound used to compare the square heights. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import CoveringFamilyUP MetricClosedBalls MetricDensities MetricDensityNumericalBounds
  EuclideanBallVolume ExtendedRealBounds PositiveRadiusLimits PositiveRadiusLimitBounds MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicMassBound.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (m : nat) (a : X) (r : R).
Local Notation B t := (metric_closed_ball a t).
Local Notation density := (upper_metric_density m mu a).
Local Notation omega := (@euclidean_unit_ball_volume R m).

Theorem mk2_10_13_comparison_ball_mass_bound :
  is_measure mu -> (mu (B r) < +oo)%E -> (density < +oo)%E ->
  exists K : R, 0 <= K /\ forall t, 0 < t <= r -> (mu (B t) <= (K*t^+m)%:E)%E.
Proof.
move=> measure_mu finite_ball finite_upper.
have dens0 := (@metric_densities_nonnegative R X m mu a measure_mu).2.
have dens_fin : density \is a fin_num by rewrite (ge0_fin_numE dens0).
have dens_eq := fineK dens_fin.
pose c := fine density+1.
have c0 : 0 < c.
  apply: lt_le_trans ltr01 _.
  by have h := lerD (fine_ge0 dens0) (lexx (1:R)); rewrite add0r in h.
have above : (density < c%:E)%E by rewrite -{1}dens_eq lte_fin /c ltrDl ltr01.
have [delta [delta0 upper]] := (positive_radius_upper_lt_iff (metric_ball_density m mu a) c%:E).1 above.
pose b := fine (mu (B r)).
have b0 : 0 <= b := fine_ge0 (measure_nonnegative measure_mu _).
have b_fin : mu (B r) \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
have b_eq : mu (B r) = b%:E := esym (fineK b_fin).
pose K := Num.max (c*omega) (b/delta^+m).
have c_omega0 := mulr_ge0 (ltW c0) (ltW (euclidean_unit_ball_volumeE R m).2).
have K0 : 0 <= K by rewrite /K le_max c_omega0.
exists K; split; first exact K0.
move=> t /andP[t0 tr].
case: (ltP t delta)=> [small | delta_t].
- have value : positive_radius_values (metric_ball_density m mu a) delta (metric_ball_density m mu a t)
    by exists t; split; first by rewrite t0 small.
  have below := ltW (le_lt_trans (extended_real_sup_upper value) upper).
  have small_ball := @metric_ball_density_value_bound R X m mu a t c t0 below.
  apply: le_trans small_ball _; rewrite lee_fin mulrA.
  have compare : c*omega <= K by rewrite /K le_max lexx.
  exact: (@ler_wpM2r R (t^+m) (exprn_ge0 _ (ltW t0)) _ _ compare).
have included : B t `<=` B r by move=> x hx; exact: le_trans hx tr.
apply: le_trans (measure_mono measure_mu included) _.
rewrite b_eq lee_fin.
have power_positive : 0 < delta^+m := exprn_gt0 m delta0.
have power_le : delta^+m <= t^+m := lerXn2r m (ltW delta0) (ltW t0) delta_t.
have relative := ler_wpM2l (divr_ge0 b0 (ltW power_positive)) power_le.
rewrite divfK ?gt_eqF // in relative.
have compare : b/delta^+m <= K by rewrite /K le_max lexx orbT.
exact: le_trans relative (@ler_wpM2r R (t^+m) (exprn_ge0 _ (ltW t0)) _ _ compare).
Qed.

End ComparisonDyadicMassBound.
