(** Federer (1969), 4.3.14, p. 453: use a small ball about
    [(1+s)b] to detect the radial direction in the approximate
    tangent cone of a homogeneous measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import RealNormUP NormMetric MetricClosedBalls MeasureUP
  MeasureBasic MeasureRestriction MetricDensities MetricDensityNumericalBounds
  MetricDensityZero PositiveRadiusCommonOrderLimit PositiveRadiusLimits
  ExtendedRealBounds EuclideanBallVolume MeasureApproximateTangentUP
  MeasureApproximateTangentCriterion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeDirectionalDensity.
Variables (R : realType) (X : lmodType R) (N : X -> R).
Hypothesis hN : is_real_norm N.
Local Notation M := (real_norm_metric_space hN).
Local Notation B := (@metric_closed_ball R M).
Local Notation A := (@euclidean_unit_ball_volume R).
Variable (m : nat) (mu : set X -> \bar R).
Hypotheses (hmu : is_measure mu)
  (hHom : forall (a : R), 0<a -> forall E : set X,
    mu ((fun x => a *: x) @` E) = ((a^+m)%:E * mu E)%E).

(** Federer (1969), 4.3.14, p. 453, from the direction criterion
    of 3.2.16, pp. 252–253. The normalization is 2.10.19, p. 181.
    A lower bound for [B(b,s*q/(1+s))] gives a lower bound for
    its dilation inside [E(b,b,e) ∩ B(b,s*(N b+q))], with [q=e/2]. *)
Lemma current_cone_directional_density (b : X) (c : R) : 0<c ->
  (c%:E < @lower_metric_density R M m mu b)%E ->
  measure_approximate_tangent_cone hN mu m b b.
Proof.
move=> hc hLower.
have [d [hd hSmall]] := (@positive_radius_lower_gt_iff R
  (@metric_ball_density R M m mu b) c%:E).1 hLower.
apply: (@measure_approximate_tangent_directional_criterion R X N hN
  mu m b b hmu).2=> e he.
pose E := approximate_direction_cone N b b e.
pose nu := measure_restrict mu E.
have hnu : is_measure nu := measure_restrict_is_measure hmu E.
have hNonneg := (@metric_densities_nonnegative R M m nu b hnu).2.
rewrite lt_neqAle hNonneg andbT; apply/negP=> /eqP hZero.
pose q := e/2.
have hq : 0<q by rewrite /q; lra.
have hqe : q<e by rewrite /q; lra.
pose L := N b + q.
have hb := real_seminorm_nonnegative hN.1 b.
have hL : 0<L by rewrite /L; lra.
pose eta := c * (q/L)^+m / 2.
have hp : 0<c * (q/L)^+m by rewrite mulr_gt0 // exprn_gt0 // divr_gt0.
have heta : 0<eta by rewrite /eta; lra.
have [D [hD hBound]] := (@metric_upper_density_zero_iff_small R M m nu b
  hnu).1 (esym hZero) eta heta.
pose s := Num.min (d/q) (D/L) / 2.
have hdq : 0<d/q := divr_gt0 hd hq.
have hDL : 0<D/L := divr_gt0 hD hL.
have hs0 : 0 < Num.min (d/q) (D/L) by rewrite lt_min hdq hDL.
have hs : 0<s by rewrite /s; lra.
have hsMin : s < Num.min (d/q) (D/L) by rewrite /s; lra.
have hsq : s*q < d.
  rewrite -ltr_pdivlMr //; apply: lt_le_trans hsMin _.
  by rewrite ge_min lexx.
have hsL : s*L < D.
  rewrite -ltr_pdivlMr //; apply: lt_le_trans hsMin _.
  by rewrite ge_min lexx orbT.
pose a := 1+s.
have ha1 : 1<a by rewrite /a; lra.
have ha : 0<a := lt_trans ltr01 ha1.
pose r := s*q/a.
have hr : 0<r by rewrite /r divr_gt0 // mulr_gt0.
have har : a*r = s*q.
  by rewrite mulrC /r divfK ?(gt_eqF ha).
have hrd : r<d.
  apply: le_lt_trans _ hsq.
  rewrite /r ler_pdivrMr //.
  have hLe := ler_wpM2l (ltW (mulr_gt0 hs hq)) (ltW ha1).
  by rewrite mulr1 in hLe.
have hsL0 : 0<s*L := mulr_gt0 hs hL.
have hv : positive_radius_values (@metric_ball_density R M m mu b) d
    (@metric_ball_density R M m mu b r).
  exists r; split=> //; by apply/andP.
have hRaw := @metric_ball_density_value_large R M m mu b r c hr
  (lt_le_trans hSmall (extended_real_inf_lower hv)).
have hIncl : (fun y : X => a *: y) @` B b r `<=` E `&` B b (s*L).
  move=> _ [y hy <-].
  have hNy : N (y-b) <= r.
    by move: hy; rewrite /metric_closed_ball /= real_norm_metric_distanceE
      (real_seminorm_subtract hN.1 b y).
  have hDiff : a *: y - b = s *: b + a *: (y-b).
    by rewrite scalerBr addrCA -scalerBl /a opprD addrCA subrr addr0 scaleN1r.
  have hSmallBall : N (a *: (y-b)) <= s*q.
    have h := ler_wpM2l (ltW ha) hNy.
    by rewrite har in h; rewrite (real_seminorm_scale hN.1) (gtr0_norm ha).
  split.
  - exists s^-1; split; first by rewrite invr_gt0.
    rewrite hDiff scalerDr scalerA mulVf ?(gt_eqF hs) // scale1r addrAC subrr add0r.
    rewrite (real_seminorm_scale hN.1) gtr0_norm ?invr_gt0 //.
    have hInv : 0<=s^-1 by rewrite invr_ge0; exact: ltW hs.
    have hBoundS := ler_wpM2l hInv hSmallBall.
    rewrite mulrA mulVf ?(gt_eqF hs) // mul1r in hBoundS.
    exact: le_lt_trans hBoundS hqe.
  rewrite /metric_closed_ball /= real_norm_metric_distanceE
    (real_seminorm_subtract hN.1 b (a *: y)) hDiff.
  apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
  rewrite (real_seminorm_scale hN.1 s b) (gtr0_norm hs) /L mulrDr.
  exact: lerD (lexx _) hSmallBall.
have hMass := @measure_mono R M mu hmu _ _ hIncl.
rewrite hHom // in hMass.
have haPow : (0 < (a^+m)%:E)%E by rewrite lte_fin exprn_gt0.
have hLarge : (((a^+m)*(c*(A m*r^+m)))%:E < nu (B b (s*L)))%E.
  apply: lt_le_trans _ hMass.
  by rewrite EFinM [((a^+m)%:E * _)%E]muleC
    [((a^+m)%:E * mu _)%E]muleC lte_pmul2r // fin_numE.
have hUpper := @metric_ball_density_value_bound R M m nu b (s*L) eta
  hsL0 (hBound (s*L) (introT andP (conj hsL0 hsL))).
have hAlg : a^+m * (c*(A m*r^+m)) = (c*(q/L)^+m) * (A m*(s*L)^+m).
  have hProd : (q/L)^+m * (s*L)^+m = (s*q)^+m.
    by rewrite -exprMn [s*L]mulrC -mulrA [L^-1 * _]mulrA
      mulVf ?(gt_eqF hL) // mul1r mulrC.
  have hRight : (c*(q/L)^+m) * (A m*(s*L)^+m) =
      c*A m * ((q/L)^+m * (s*L)^+m) by ring.
  have hAR : (a*r)^+m = a^+m*r^+m by rewrite exprMn.
  rewrite hRight hProd -har hAR.
  by rewrite (mulrCA (a^+m) c (A m*r^+m)) (mulrCA (a^+m) (A m) (r^+m)) mulrA.
have hDen := metric_ball_density_denominator_positive m hsL0.
have hStrict : eta * (A m*(s*L)^+m) < (c*(q/L)^+m) * (A m*(s*L)^+m).
  rewrite ltr_pM2r // /eta; lra.
move: (lt_le_trans hLarge hUpper).
by rewrite lte_fin hAlg ltNge (ltW hStrict).
Qed.
End CurrentConeDirectionalDensity.
