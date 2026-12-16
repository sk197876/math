(** Allard and Almgren (1976), Section 3, proof of (6).
    Upper semicontinuity of the density and the local lower bound
    in Section 2(5) give lower density at least one for the
    reciprocal-density weight at every support point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP
  FatouNullRestriction MeasureDensity SummableRealFunctionUP RealFiniteDensityIntegral
  NonnegativeDensitySetLowerBound ContinuousRadonDensity PositiveRadiusLimits PositiveRadiusLowerApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutNormalizedLowerDensity.
Variables (R : realType) (X : metricType R).
Variables (mu : set X -> \bar R) (S : set X) (theta : X -> R).
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation recip := (fun x => (theta x)^-1).
Local Notation nu := (measure_with_density mu (real_total_integrand recip)).

Theorem allard_almgren_3_normalized_lower_density (a : X) (D : R) :
  is_measure mu -> measure_almost_everywhere mu S -> S a -> (forall x, 0 <= theta x) ->
  (forall x, S x -> 0 < theta x) -> 0 < D ->
  (forall r, 0 < r < D -> ((theta a*(2*r))%:E <= mu (B a r))%E) ->
  (forall t, theta a < t -> exists d, 0 < d /\ forall x, S x -> B a d x -> theta x <= t) ->
  (1 <= positive_radius_lower_limit (fun r => (nu (B a r)*(2*r)^-1%:E)%E))%E.
Proof.
move=> measure_mu full_S Sa theta_nonneg theta_pos D0 lower upper.
have a0 := theta_pos a Sa.
have reciprocal0 x : 0 <= recip x by rewrite invr_ge0.
have density := measure_with_density_laws mu (real_total_integrand recip).
have is_nu := @measure_with_density_is_measure R X mu measure_mu (real_total_integrand recip)
  (@continuous_radon_density_nonnegative R X mu measure_mu recip reciprocal0).
apply: (@positive_radius_lower_approximate_bound R _ 1)=> e e0.
case: (ltP e 1)=> e1; last first.
  exists D; split=> // r /andP[r0 _].
  apply: le_trans _ (mule_ge0 (measure_nonnegative is_nu (B a r)) _).
  - by rewrite lee_fin subr_le0.
  by rewrite lee_fin invr_ge0 mulr_ge0 ?ler0n ?ltW.
pose c := 1-e.
have c0 : 0 < c by rewrite /c subr_gt0.
have c1 : c < 1 by rewrite /c; lra.
have theta_upper : theta a < theta a/c.
  rewrite ltr_pdivlMr //; nra.
have [d [d0 on_ball]] := upper _ theta_upper.
exists (Num.min d D); split; first by rewrite lt_min d0 D0.
move=> r /andP[r0 rmin].
have rd : r < d by move: rmin; rewrite lt_min=> /andP[].
have rD : r < D by move: rmin; rewrite lt_min=> /andP[].
have target := lower r (andb_true_intro (conj r0 rD)).
have coef0 : 0 < c/theta a by rewrite divr_gt0.
have near x : (B a r `&` S) x -> ((c/theta a)%:E <= (recip x)%:E)%E.
  move=> [in_B Sx].
  have cap := on_ball x Sx (lt_trans in_B rd).
  have positive_x := theta_pos x Sx.
  have cap_scaled := ler_wpM2l (ltW c0) cap.
  rewrite [c*(theta a/c)]mulrC divfK ?gt_eqF // in cap_scaled.
  rewrite lee_fin -(mul1r (recip x)) ler_pdivrMr //.
  rewrite mulrAC ler_pdivlMr // mul1r.
  exact: cap_scaled.
have weighted := @nonnegative_density_set_lower_bound R X mu nu measure_mu (fun x => (recip x)%:E)
  (B a r `&` S) (c/theta a) (real_finite_density_total_laws density)
  (fun x => ltac:(by rewrite lee_fin; exact: reciprocal0 x)) coef0 near.
rewrite (@measure_conull_intersection_value R X mu measure_mu S (B a r) full_S) in weighted.
have coefE0 : (0 <= (c/theta a)%:E)%E by rewrite lee_fin ltW.
have scaled := lee_wpmul2l coefE0 target.
rewrite -EFinM mulrA divfK ?gt_eqF // in scaled.
have inclusion : B a r `&` S `<=` B a r by move=> x [].
have bound := le_trans scaled (le_trans weighted (measure_mono is_nu inclusion)).
have two_r : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have mul_nonneg : (0 <= (2*r)^-1%:E)%E by rewrite lee_fin invr_ge0 ltW.
have divided := lee_wpmul2r mul_nonneg bound.
by rewrite -EFinM -mulrA mulfV ?gt_eqF ?mulr1 in divided.
Qed.

End SphericalCutNormalizedLowerDensity.
