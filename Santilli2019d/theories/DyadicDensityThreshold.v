(** Santilli (2019), Lemma 3.6, p. 1023, proof of (3) implies (1).
    The dyadic annulus argument following Lemma 2.7 also works for
    a general distance and a power of its scale. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring lra.
From Federer Require Import MetricClosedBalls MetricDensities MetricDensityNumericalBounds
  MetricDensityZero PartialFunctionUP MeasureUP MeasureBasic MeasureRestriction
  MeasureIndexedCover NonnegativeSum GeometricErrorBudget DyadicScaleBounds EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DyadicDensityThreshold.
Variables (R : realType) (X : metricType R) (m k : nat).
Variables (mu : set X -> \bar R) (a : X) (error : X -> R).
Local Notation B r := (@metric_closed_ball R X a r).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation w j := (((2^j)%N)%:R^-1 : R).

Theorem santilli_3_6_dyadic_density_threshold :
  (0 < m)%N -> is_measure mu ->
  (forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (mu (B r `&` [set z | (e*r^+k < error z)%R]) <= (eta*r^+m)%:E)%E) ->
  forall e : R, 0 < e ->
    partial_function_graph (metric_density m
      (measure_restrict mu ([set z | e*(mdist a z)^+k < error z] `\` [set a]))) a 0%E.
Proof.
move=> m0 measure_mu small e e0.
pose bad := [set z | e*(mdist a z)^+k < error z] `\` [set a].
pose nu := measure_restrict mu bad.
have measure_nu := measure_restrict_is_measure measure_mu bad.
apply: (@metric_density_zero_iff_upper_zero R X m nu a measure_nu).2.
apply: (@metric_upper_density_zero_iff_small R X m nu a measure_nu).2=> eps eps0.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
pose eta := eps*omega/2.
pose transfer := e*(2:R)^-k.
have eta0 : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?ltr0n.
have transfer0 : 0 < transfer by rewrite /transfer mulr_gt0 ?invr_gt0 ?exprn_gt0 ?ltr0n.
have [d [d0 bounds]] := small transfer eta transfer0 eta0.
exists d; split=> // r /andP[r0 rd].
pose t j := r*w j.
have w1 j : w j <= 1.
  by have h := @dyadic_side_antitone R 0 j (leq0n j); rewrite expn0 invr1 in h.
have t0 j : 0 < t j := mulr_gt0 r0 (@dyadic_side_positive R j).
have small_t j : 0 < t j < d.
  rewrite (t0 j); apply: le_lt_trans _ rd.
  by rewrite /t -[leRHS]mulr1 ler_pM2l.
pose F j := B (t j) `&` [set z | transfer*(t j)^+k < error z].
have cover : B r `&` bad `<=` \bigcup_j F j.
  move=> z [near [large different]].
  have dist0 : 0 < mdist a z.
    rewrite mdist_gt0; apply/eqP=> same; apply: different.
    exact: esym same.
  have ratio0 : 0 < mdist a z/r := divr_gt0 dist0 r0.
  have ratio1 : mdist a z/r <= w 0%N.
    by rewrite expn0 invr1 ler_pdivrMr // mul1r.
  have [j [_ lo hi]] := @dyadic_scale_bracket R 0 (mdist a z/r) ratio0 ratio1.
  have lower : t j.+1 <= mdist a z.
    by apply: ltW; move: lo; rewrite ltr_pdivlMr // /t mulrC.
  have upper : mdist a z <= t j.
    by move: hi; rewrite ler_pdivrMr // /t mulrC.
  exists j=> //; split; first exact: upper.
  have halve : t j.+1 = t j/2 by rewrite /t dyadic_side_successor mulrA.
  have factor : transfer*(t j)^+k = e*(t j.+1)^+k.
    by rewrite /transfer halve [((t j)/2)^+k]exprMn exprVn -mulrA [(t j)^+k*(2:R)^-k]mulrC.
  rewrite /mkset factor; apply: le_lt_trans _ large.
  apply: (@ler_wpM2l R e (ltW e0)).
  exact: (lerXn2r k (ltW (t0 j.+1)) (ltW dist0) lower).
have m_power j : (w j)^+m <= w j.
  have whalf : 0 <= w j := ltW (@dyadic_side_positive R j).
  have compare := @ler_wiXn2l R (w j) whalf (w1 j) m 1%N m0.
  by rewrite expr1 in compare.
pose c := eta*r^+m.
have c0 : 0 < c := mulr_gt0 eta0 (exprn_gt0 m r0).
have budget j : geometric_error_budget (4*c) j = c*w j.
  have half : (4*c)/2 = 2*c by field.
  by rewrite /geometric_error_budget /geometric_error_tail half natrX -exprVn exprSr; field.
have count := @measure_indexed_cover R X nat mu measure_mu (B r `&` bad) setT F (countableP _) cover.
have sum_bound : (nonnegative_sum setT (fun j => mu (F j)) <= (2*c)%:E)%E.
  have b := @geometric_error_sum_bound R (4*c) (mulr_gt0 (ltr0n R 4) c0).
  have half : (4*c)/2 = 2*c by field.
  rewrite half in b; apply: le_trans _ b.
  apply: nonnegative_sum_mono=> j _.
  apply: le_trans (bounds _ (small_t j)) _.
  rewrite budget lee_fin /t [((r*w j)^+m)]exprMn mulrA.
  exact (@ler_wpM2l R c (ltW c0) _ _ (m_power j)).
have mass : (mu (B r `&` bad) <= (eps*(omega*r^+m))%:E)%E.
  have factor : 2*c = eps*(omega*r^+m) by rewrite /c /eta; field.
  by rewrite -factor; exact: le_trans count sum_bound.
have den0 := metric_ball_density_denominator_positive m r0.
rewrite /metric_ball_density /nu /measure_restrict (setIC bad) inver (gt_eqF den0).
have inv_den0 : (0 <= ((omega*r^+m)^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have scaled := lee_wpmul2r inv_den0 mass.
rewrite -EFinM in scaled.
have cancel : eps*(omega*r^+m)*(omega*r^+m)^-1 = eps by rewrite -mulrA mulfV ?gt_eqF // mulr1.
by rewrite cancel in scaled.
Qed.

End DyadicDensityThreshold.
