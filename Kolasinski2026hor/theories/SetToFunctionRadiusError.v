(** Kolasiński, proof of Lemma 10.11. The projected Hausdorff
    error, the Taylor remainder and the density of the missing
    base combine into the small-ball Lebesgue error estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import LipschitzUP MetricClosedBalls HausdorffMeasure PositiveRadiusLimits
  PositiveRadiusLimitBounds ExtendedRealBounds MeasureUP MeasureBasic MeasureRestriction
  MeasureSplit MetricDensities MetricDensityNumericalBounds MetricDensityZero PartialFunctionUP
  EuclideanLebesgueDimensions GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanBallVolume.
From MK2 Require Import SetToFunctionGraphError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadiusError.
Variables (R : realType) (Y Z : metricType R) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R Z m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (A : set X) (D : set Z) (x : X) (F : X -> Z) (p : Z -> X).
Variables (f h P : X -> Y) (distance : Z -> \bar R).
Variables (C K rho Gamma : R).
Local Notation B r := (@metric_closed_ball R X x r).
Local Notation a := (F x).
Local Notation BZ r := (@metric_closed_ball R Z a r).
Local Notation excess s t := (D `&` BZ s `&` [set z | (t%:E < distance z)%E]).

Theorem mk2_10_11_radius_error_estimate :
  (0 < k)%N -> A x -> F @` A `<=` D ->
  is_metric_lipschitz_bound A F C -> 0 < C -> 0 < K -> 0 < rho -> 0 <= Gamma ->
  is_metric_lipschitz_bound setT p 1 -> (forall y, A y -> p (F y) = y) ->
  (forall y, A y -> mdist a (F y) < rho -> (distance (F y) < rho%:E)%E ->
    ((mdist (f y) (h y))%:E <= K%:E * distance (F y))%E) ->
  (forall y, B rho y -> mdist (h y) (P y) <= Gamma*(mdist x y)^+k.+1) ->
  (forall e : R, 0 < e ->
    positive_radius_upper_limit (fun s => (H (excess s (e*s^+k)%R)/(omega*s^+m)%:E)%E) = 0%E) ->
  partial_function_graph (metric_density m (measure_restrict L (~` A))) x 0%E ->
  forall epsilon eta : R, 0 < epsilon -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (L (B r `&` [set y | (epsilon*r^+k < mdist (f y) (P y))%R]) <= (eta*r^+m)%:E)%E.
Proof.
move=> k0 Ax image lip C0 K0 rho0 Gamma0 p_lip left_inverse vertical taylor ambient_density base_density
  epsilon eta epsilon0 eta0.
have measure_L := @euclidean_lebesgue_is_measure R m.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
pose e := epsilon/(2*K*C^+k).
have e0 : 0 < e by rewrite /e divr_gt0 // !mulr_gt0 ?ltr0n ?exprn_gt0.
pose b := eta/(2*omega*C^+m).
have b0 : 0 < b by rewrite /b divr_gt0 // !mulr_gt0 ?ltr0n ?exprn_gt0.
pose ratio s := (H (excess s (e*s^+k)%R)/(omega*s^+m)%:E)%E.
have small_upper : (positive_radius_upper_limit ratio < b%:E)%E.
  by rewrite /ratio (ambient_density _ e0) lte_fin.
have [s [s0 s_bound]] := (@positive_radius_upper_lt_iff R ratio b%:E).1 small_upper.
pose nu := measure_restrict L (~` A).
have measure_nu := measure_restrict_is_measure measure_L (~` A).
have density_nu := (@metric_density_zero_iff_upper_zero R X m nu x measure_nu).1 base_density.
have base_eps0 : 0 < eta/(2*omega) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have [t [t0 t_bound]] := (@metric_upper_density_zero_iff_small R X m nu x measure_nu).1
  density_nu _ base_eps0.
pose d := Num.min (Num.min rho (Num.min s 1/C)) (Num.min t (Num.min (rho/(C*(e+1))) (epsilon/(2*(Gamma+1))))).
have e1 : 0 < e+1 by rewrite ltr_wpDr ?ltr01 ?ltW.
have Gamma1 : 0 < Gamma+1 by lra.
have d0 : 0 < d.
  have ds0 : 0 < Num.min s 1/C by rewrite divr_gt0 ?lt_min ?s0 ?ltr01.
  have dr0 : 0 < rho/(C*(e+1)) by rewrite divr_gt0 ?mulr_gt0.
  have dt0 : 0 < epsilon/(2*(Gamma+1)) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
  by rewrite /d !lt_min rho0 ds0 t0 dr0 dt0.
exists d; split=> // r /[dup] r_range /andP[r0 small].
have r_bounds : [ /\ r < rho, r < Num.min s 1/C, r < t, r < rho/(C*(e+1)) & r < epsilon/(2*(Gamma+1)) ].
  by move: small; rewrite /d !lt_min=> /andP[/andP[a1 a2] /andP[a3 /andP[a4 a5]]]; split.
have [r_rho r_s r_t r_distance r_Taylor] := r_bounds.
have Cr0 := mulr_gt0 C0 r0.
have /andP[Cr_s Cr_one] : (C*r < s) && (C*r < 1).
  by move: r_s; rewrite ltr_pdivlMr // mulrC lt_min.
have Gamma_r : Gamma*r <= epsilon/2.
  move: r_Taylor; rewrite ltr_pdivlMr ?mulr_gt0 ?ltr0n // => r_Taylor.
  have Gamma_le : Gamma <= Gamma+1 by rewrite lerDl ler01.
  have wr := @ler_wpM2r R r (ltW r0) _ _ Gamma_le.
  have second : (Gamma+1)*r <= epsilon/2.
    rewrite ler_pdivlMr ?ltr0n //.
    have arrange : (Gamma+1)*r*2 = r*(2*(Gamma+1)) by ring.
    by rewrite arrange; exact: ltW r_Taylor.
  exact: le_trans wr second.
have Cr_rho : C*r < rho.
  have cf0 : 0 < C*(e+1) := mulr_gt0 C0 e1.
  move: r_distance; rewrite ltr_pdivlMr // => r_distance.
  have one_le : 1 <= 1+e by rewrite lerDl ltW.
  have wr := ler_wpM2l (ltW Cr0) one_le.
  by rewrite addrC mulr1 in wr; apply: le_lt_trans wr _; rewrite mulrAC mulrC.
have scale : K*(e*(C*r)^+k) = epsilon/2*r^+k.
  have power0 : 0 < C^+k := exprn_gt0 k C0.
  rewrite /e [(C*r)^+k]exprMn.
  field; by rewrite ?mulf_eq0 ?(gt_eqF power0) ?(gt_eqF K0) ?pnatr_eq0.
pose bad := A `&` B r `&` [set y | epsilon/2*r^+k < mdist (f y) (h y)].
have graph_bad : F @` bad `<=` excess (C*r) (e*(C*r)^+k).
  move=> z [y [[Ay near] vertical_large] <-].
  have F_near : mdist a (F y) <= C*r := le_trans (lip.2 x y Ax Ay) (ler_wpM2l (ltW C0) near).
  split; first by split=> //; apply: image; exists y.
  change (((e*(C*r)^+k)%:E < distance (F y))%E).
  rewrite ltNge; apply/negP=> distance_small.
  have upper : (distance (F y) < rho%:E)%E.
    apply: le_lt_trans distance_small _; rewrite lte_fin.
    have power_bound : (C*r)^+k <= C*r.
      have compare := @ler_wiXn2l R (C*r) (ltW Cr0) (ltW Cr_one) k 1%N k0.
      by rewrite expr1 in compare.
    apply: le_lt_trans (ler_wpM2l (ltW e0) power_bound) _.
    move: r_distance; rewrite ltr_pdivlMr ?mulr_gt0 // => hd.
    have e_le : e <= e+1 by rewrite lerDl ler01.
    have bound := @ler_wpM2l R (C*r) (ltW Cr0) _ _ e_le.
    have arrange : C*r*(e+1) = r*(C*(e+1)) by ring.
    by rewrite arrange in bound; rewrite [e*(C*r)]mulrC; exact: le_lt_trans bound hd.
  have cmp := vertical y Ay (le_lt_trans F_near Cr_rho) upper.
  have K_nonnegative : (0 <= K%:E)%E by rewrite lee_fin ltW.
  have le_bound := le_trans cmp (lee_wpmul2l K_nonnegative distance_small).
  by rewrite -EFinM scale lee_fin leNgt vertical_large in le_bound.
have s_range : 0 < C*r < s by rewrite Cr0 Cr_s.
have ratio_le : (ratio (C*r)%R <= b%:E)%E.
  have member : positive_radius_values ratio s (ratio (C*r)) by exists (C*r).
  exact: ltW (le_lt_trans (extended_real_sup_upper member) s_bound).
have H_mass : (H (excess (C*r)%R (e*(C*r)^+k)%R) <= (eta/2*r^+m)%:E)%E.
  have den0 := metric_ball_density_denominator_positive m Cr0.
  move: ratio_le; rewrite /ratio inver (gt_eqF den0) (lee_pdivrMr _ _ den0) -EFinM.
  have cancel : b*(omega*(C*r)^+m) = eta/2*r^+m.
    have power0 : 0 < C^+m := exprn_gt0 m C0.
    rewrite /b [(C*r)^+m]exprMn.
    field; by rewrite ?mulf_eq0 ?(gt_eqF power0) ?(gt_eqF omega0) ?pnatr_eq0.
  by rewrite cancel.
have L_bad : (L bad <= (eta/2*r^+m)%:E)%E.
  apply: le_trans (@mk2_10_11_graph_measure_comparison R Z m p F A p_lip left_inverse bad _) _.
  - by move=> y [[Ay _] _].
  exact: le_trans (measure_mono (@hausdorff_measure_is_measure R Z m) graph_bad) H_mass.
have L_holes : (L ((~` A) `&` B r) <= (eta/2*r^+m)%:E)%E.
  have density_bound := t_bound r (andb_true_intro (conj r0 r_t)).
  have bound := @metric_ball_density_value_bound R X m nu x r (eta/(2*omega)) r0 density_bound.
  have cancel : eta/(2*omega)*(omega*r^+m) = eta/2*r^+m by field; by rewrite ?gt_eqF ?pnatr_eq0.
  by rewrite cancel in bound.
have cover : B r `&` [set y | epsilon*r^+k < mdist (f y) (P y)] `<=` bad `|` ((~` A) `&` B r).
  move=> y [near error]; case: (pselect (A y))=> Ay; last by right.
  left; split; first by split.
  have near_rho : B rho y := le_trans near (ltW r_rho).
  have near0 : 0 <= mdist x y := mdist_ge0 _ _.
  have powers := lerXn2r k.+1 near0 (ltW r0) near.
  have Taylor_bound := le_trans (taylor y near_rho) (ler_wpM2l Gamma0 powers).
  have size := @ler_wpM2r R (r^+k) (exprn_ge0 k (ltW r0)) _ _ Gamma_r.
  have factor : Gamma*r^+k.+1 = Gamma*r*r^+k by rewrite exprS mulrA.
  rewrite -factor in size.
  have compare := le_trans (metric_triangle (f y) (h y) (P y))
    (lerD (lexx _) (le_trans Taylor_bound size)).
  have large := lt_le_trans error compare.
  change (epsilon/2*r^+k < mdist (f y) (h y)); lra.
have bound := @measure_binary_cover R X L measure_L _ bad _ cover.
apply: le_trans bound _.
have add_bound := leeD L_bad L_holes.
rewrite -EFinD in add_bound.
have cancel : eta/2*r^+m+eta/2*r^+m = eta*r^+m.
  have halves : eta/2+eta/2 = eta by lra.
  by rewrite -mulrDl halves.
by rewrite cancel in add_bound.
Qed.

End RadiusError.
