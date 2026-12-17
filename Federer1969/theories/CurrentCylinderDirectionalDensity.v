(** Federer (1969), 4.3.15, p. 455. A translated small
    ball detects the cylinder direction in the approximate tangent
    cone, using the criterion of 3.2.16, pp. 252–253. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import RealNormUP NormMetric MetricClosedBalls MeasureUP
  MeasureBasic MeasureRestriction MetricDensities MetricDensityNumericalBounds
  MetricDensityZero PositiveRadiusCommonOrderLimit PositiveRadiusLimits
  ExtendedRealBounds EuclideanBallVolume TangentConeUP MeasureApproximateTangentUP
  MeasureApproximateTangentCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_cylinder_directional_density]: for
    positive lower density at b, invariance under the translations
    of 4.3.15, p. 455, gives positive upper density in every
    direction cone E(b,u,e) of 3.2.16, p. 252.
    The normalization of the ball is 2.10.19, p. 181. *)
Lemma current_cylinder_directional_density (R : realType)
    (X : lmodType R) (N : X -> R) (hN : is_real_norm N)
    (m : nat) (mu : set X -> \bar R) (b u : X) (c : R) :
  is_measure mu ->
  (forall (s : R) (E : set X), mu ((fun y => s*:u+y) @` E) = mu E) ->
  0 < c -> (c%:E < @lower_metric_density R (real_norm_metric_space hN) m mu b)%E ->
  measure_approximate_tangent_cone hN mu m b u.
Proof.
move=> hm hInv hc hLower.
pose M := real_norm_metric_space hN.
pose B := @metric_closed_ball R M.
pose A := @euclidean_unit_ball_volume R m.
have [d [hd hSmall]] := (@positive_radius_lower_gt_iff R
  (@metric_ball_density R M m mu b) c%:E).1 hLower.
apply: (@measure_approximate_tangent_directional_criterion R X N hN
  mu m b u hm).2=> e he.
pose E := approximate_direction_cone N b u e.
pose nu := measure_restrict mu E.
have hNu := measure_restrict_is_measure hm E.
have hNonneg := (@metric_densities_nonnegative R M m nu b hNu).2.
rewrite lt_neqAle hNonneg andbT; apply/negP=> /eqP hZero.
pose q := e/2.
have hq : 0 < q by rewrite /q; lra.
have hqe : q < e by rewrite /q; lra.
pose L := N u+q.
have hL : 0 < L by have h := ler_ltD (real_seminorm_nonnegative hN.1 u) hq;
  rewrite add0r in h.
pose eta := c * (q/L)^+m/2.
have hp : 0 < c*(q/L)^+m by rewrite mulr_gt0 // exprn_gt0 // divr_gt0.
have hEta : 0 < eta by rewrite /eta; lra.
have [D [hD hBound]] := (@metric_upper_density_zero_iff_small R M m nu b
  hNu).1 (esym hZero) eta hEta.
pose s := Num.min (d/q) (D/L)/2.
have hpq : 0 < d/q := divr_gt0 hd hq.
have hpL : 0 < D/L := divr_gt0 hD hL.
have hs0 : 0 < Num.min (d/q) (D/L) by rewrite lt_min hpq hpL.
have hs : 0 < s by rewrite /s; lra.
have hsMin : s < Num.min (d/q) (D/L) by rewrite /s; lra.
have hsq : s*q < d.
  rewrite -ltr_pdivlMr //; apply: lt_le_trans hsMin _.
  by rewrite ge_min lexx.
have hsL : s*L < D.
  rewrite -ltr_pdivlMr //; apply: lt_le_trans hsMin _.
  by rewrite ge_min lexx orbT.
have hr : 0 < s*q := mulr_gt0 hs hq.
have ht : 0 < s*L := mulr_gt0 hs hL.
have hVal : positive_radius_values (@metric_ball_density R M m mu b) d
    (@metric_ball_density R M m mu b (s*q)).
  exists (s*q); split=> //; by apply/andP.
have hRaw := @metric_ball_density_value_large R M m mu b (s*q) c hr
  (lt_le_trans hSmall (extended_real_inf_lower hVal)).
have hIncl : (fun y : X => s*:u+y) @` B b (s*q) `<=` E `&` B b (s*L).
  move=> _ [y hy <-].
  have hNy : N (y-b) <= s*q.
    by move: hy; rewrite /B /metric_closed_ball /= real_norm_metric_distanceE
      (real_seminorm_subtract hN.1 b y).
  have hA : s*:u+y-b = s*:u+(y-b) by rewrite addrA.
  split.
  - exists s^-1; split; first by rewrite invr_gt0.
    rewrite hA scalerDr scalerA mulVf ?(gt_eqF hs) // scale1r addrAC subrr add0r.
    rewrite (real_seminorm_scale hN.1) gtr0_norm ?invr_gt0 //.
    rewrite (mulrC s^-1 (N (y-b))) ltr_pdivrMr // (mulrC e s).
    apply: (le_lt_trans hNy).
    by rewrite ltr_pM2l.
  rewrite /B /metric_closed_ball /= real_norm_metric_distanceE
    (real_seminorm_subtract hN.1 b (s*:u+y)) hA.
  apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
  rewrite (real_seminorm_scale hN.1 s u) (gtr0_norm hs) /L mulrDr.
  exact: lerD (lexx _) hNy.
have hMass := @measure_mono R M mu hm _ _ hIncl.
rewrite hInv in hMass.
have hLarge : ((c*(A*(s*q)^+m))%:E < nu (B b (s*L)%R))%E.
  exact: lt_le_trans hRaw hMass.
have hUpper := @metric_ball_density_value_bound R M m nu b (s*L) eta
  ht (hBound (s*L) (introT andP (conj ht hsL))).
have hAlg : c*(A*(s*q)^+m) = (c*(q/L)^+m)*(A*(s*L)^+m).
  have hProd : (q/L)^+m * (s*L)^+m = (s*q)^+m.
    rewrite -exprMn [s*L]mulrC -mulrA [L^-1 * _]mulrA
      mulVf ?(gt_eqF hL) // mul1r.
    by rewrite mulrC.
  rewrite -hProd; ring.
have hDen := metric_ball_density_denominator_positive m ht.
have hStrict : eta*(A*(s*L)^+m) < (c*(q/L)^+m)*(A*(s*L)^+m).
  rewrite ltr_pM2r // /eta; lra.
move: (lt_le_trans hLarge hUpper).
by rewrite lte_fin hAlg ltNge (ltW hStrict).
Qed.
