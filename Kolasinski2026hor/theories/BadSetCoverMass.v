(** MK2, proof of Lemma 8.2(r). Use separate witnessing balls
    for the variation and the squared tilt and add the two
    mass bounds. The squared tilt comparison is the consequence
    of Allard 8.9 and Hölder's inequality on a witnessing ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  MeasureUP MeasureBasic BorelRegularMeasureUP StieltjesContinuityPoints
  RealPower RealPowerDivision RealPowerExponentOrder PowerCantorProductScalar.
From Menne2012 Require Import ApproximationBadSet.
From MK2 Require Import BadSetBesicovitchCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadSetCoverMass.
Variables (R : realType) (n : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Ball := (@metric_closed_ball R X).
Local Notation p m := (1 - (m%:R : R)^-1).
Local Notation beta m := ((p m)^-1).

Theorem mk2_8_2_r_shortened_bad_set :
  exists N : nat, (0 < N)%N /\
  forall (m : nat) (mu variation tilt squared_tilt : set X -> \bar R)
         (o : X) (cylinder W : set X) (s r gamma : R),
    (2 <= m)%N -> 0 < s -> 0 < r -> 0 < gamma <= 1 ->
    is_measure mu -> is_measure variation -> is_measure squared_tilt ->
    is_borel_regular_measure variation -> is_borel_regular_measure squared_tilt ->
    (mu W < +oo /\ variation W < +oo /\ squared_tilt W < +oo)%E ->
    (forall x rho, Ball o s x -> 0 < rho < 2 * Num.min s r -> Ball x rho `<=` W) ->
    (forall x rho, Ball o s x -> 0 < rho < 2 * Num.min s r ->
      fine (tilt (Ball x rho))^+2 <=
        2 * m%:R * fine (mu (Ball x rho)) * fine (squared_tilt (Ball x rho))) ->
    (mu (menne_approximation_bad_set mu variation tilt m cylinder (Num.min s r) gamma
           `&` Ball o s) <=
      (4 * m%:R * N%:R / (gamma^+2) *
        (real_power (fine (variation W)) (beta m) + fine (squared_tilt W)))%:E)%E.
Proof.
have [N [Np covers]] := @mk2_8_2_besicovitch_mass_bounds R n.
exists N; split=> //.
move=> m mu variation tilt squared_tilt o cylinder W s r gamma dimension sp rp /andP [gp g1]
  hm hv hs hvreg hsreg [mW [vW sW]] placement holder.
pose exponent := p m.
pose power := beta m.
have m2 : (2 <= m%:R :> R) by rewrite ler_nat.
have mp : (0 < m%:R :> R) by apply: lt_le_trans m2; rewrite ltr0n.
have inverse_m : (0 < (m%:R : R)^-1) by rewrite invr_gt0.
have inverse_half : (m%:R : R)^-1 <= 1/2.
  by rewrite -div1r ler_pdivrMr // mulrC div1r ler_pdivlMr ?ltr0n // mul1r.
have p_half : 1/2 <= exponent by rewrite /exponent; lra.
have pp : 0 < exponent by apply: lt_le_trans p_half; rewrite divr_gt0 ?ltr0n ?ltr01.
have p_one : exponent <= 1 by rewrite /exponent; lra.
have beta_range : 1 <= power <= 2.
  change (1 <= exponent^-1 <= 2).
  apply/andP; split.
  - by rewrite -div1r ler_pdivlMr // mul1r.
  - by rewrite -div1r ler_pdivrMr // mulrC -ler_pdivrMr ?ltr0n.
have radius : 0 < 2 * Num.min s r by rewrite mulr_gt0 ?ltr0n ?lt_min ?sp.
pose B := menne_approximation_bad_set mu variation tilt m cylinder (Num.min s r) gamma
  `&` Ball o s.
pose B1 := [set x | B x /\ exists rho, 0 < rho < 2 * Num.min s r /\
  menne_variation_bad_ball mu variation m gamma x rho].
pose B2 := [set x | B x /\ exists rho, 0 < rho < 2 * Num.min s r /\
  gamma^+2 * fine (mu (Ball x rho)) <
    2 * m%:R * fine (squared_tilt (Ball x rho))].
have mass_finite (nu : set X -> \bar R) (C : set X) :
    is_measure nu -> (nu W < +oo)%E -> C `<=` W ->
    nu C \is a fin_num.
  move=> hn hfin sub.
  rewrite (ge0_fin_numE (measure_nonnegative hn _)).
  exact: le_lt_trans (measure_mono hn sub) hfin.
have finite_nonnegative (nu : set X -> \bar R) (C : set X) :
    is_measure nu -> nu C \is a fin_num -> 0 <= fine (nu C).
  by move=> hn fin; rewrite -lee_fin (fineK fin); exact: measure_nonnegative.
have gamma_beta0 := real_power_nonnegative gamma^-1 power.
have squared_W_finite := mass_finite squared_tilt W hs sW (fun _ hx => hx).
have squared_W_nonnegative := finite_nonnegative squared_tilt W hs squared_W_finite.
have cover1 : (mu B1 <= (N%:R * real_power gamma^-1 power *
    real_power (fine (variation W)) power)%:E)%E.
  apply: (covers _ _ _ _ _ _ _ hm hv hvreg radius gamma_beta0 (andP beta_range).1 vW).
  move=> x [[_ hx] [rho [scale bad]]].
  have sub := placement x rho hx scale.
  have fin_m := mass_finite _ _ hm mW sub.
  have fin_v := mass_finite _ _ hv vW sub.
  have nonneg_m := finite_nonnegative _ _ hm fin_m.
  have nonneg_v := finite_nonnegative _ _ hv fin_v.
  exists rho; split=> //; split=> //.
  have bound : real_power (fine (mu (Ball x rho))) exponent <= fine (variation (Ball x rho))/gamma.
    by rewrite ler_pdivlMr // mulrC; exact: ltW bad.
  have power_bound := real_power_le_root nonneg_m
    (divr_ge0 nonneg_v (ltW gp)) pp.
  rewrite -(fineK fin_m) lee_fin.
  move: bound; rewrite power_bound real_power_division //.
  by rewrite -real_power_inverse_base // mulrC.
have cover2 : (mu B2 <= (N%:R * ((2 * m%:R)/(gamma^+2)) *
    fine (squared_tilt W))%:E)%E.
  have gp2 : 0 < gamma^+2 by rewrite exprn_gt0.
  have c2 : 0 <= (2 * m%:R)/(gamma^+2) by rewrite divr_ge0 ?mulr_ge0 ?ler0n ?ltW.
  have bound : (mu B2 <= (N%:R * ((2 * m%:R)/(gamma^+2)) *
      real_power (fine (squared_tilt W)) 1)%:E)%E.
    apply: (covers _ _ _ _ _ _ _ hm hs hsreg radius c2 (lexx _) sW).
    move=> x [[_ hx] [rho [scale bad]]].
    have sub := placement x rho hx scale.
    have fin_m := mass_finite _ _ hm mW sub.
    have fin_s := mass_finite _ _ hs sW sub.
    exists rho; split=> //; split=> //.
    rewrite -(fineK fin_m) lee_fin real_power_one_exponent;
      last exact: finite_nonnegative _ _ hs fin_s.
    have quotient : (2 * m%:R / gamma^+2) * fine (squared_tilt (Ball x rho)) =
        (2 * m%:R * fine (squared_tilt (Ball x rho))) / gamma^+2 by ring.
    by rewrite quotient ler_pdivlMr // (mulrC _ (gamma^+2)); exact: ltW bad.
  by move: bound; rewrite (real_power_one_exponent squared_W_nonnegative).
have covered : B `<=` B1 `|` B2.
  move=> x at_B.
  have [[_ [_ [rho [scale bad]]]] in_s] := at_B.
  case: bad=> bad.
  - by left; split=> //; exists rho.
  - right; split=> //; exists rho; split=> //.
    have m0 := finite_nonnegative _ _ hm (mass_finite _ _ hm mW (placement x rho in_s scale)).
    have gm0 := mulr_ge0 (ltW gp) m0.
    have tilt0 := le_lt_trans gm0 bad.
    have strict_sq : (gamma * fine (mu (Ball x rho)))^+2 < fine (tilt (Ball x rho))^+2.
      by rewrite (ltr_sqr gm0 (ltW tilt0)); exact: bad.
    have weighted := lt_le_trans strict_sq (holder x rho in_s scale).
    rewrite exprMn in weighted.
    have mass_positive : 0 < fine (mu (Ball x rho)).
      rewrite ltNge; apply/negP=> mz.
      have mass_zero : fine (mu (Ball x rho)) = 0 by apply/eqP; rewrite eq_le mz m0.
      by move: weighted; rewrite mass_zero expr0n // ?mulr0 ?mul0r ltxx.
    have regroup_left : gamma^+2 * fine (mu (Ball x rho))^+2 =
        (gamma^+2 * fine (mu (Ball x rho))) * fine (mu (Ball x rho)) by ring.
    rewrite regroup_left (mulrAC (2 * m%:R)) in weighted.
    by move: weighted; rewrite ltr_pM2r.
have bound := le_trans (measure_mono hm covered) (@measure_union_le R X mu B1 B2 hm).
apply: le_trans bound _.
apply: le_trans (leeD cover1 cover2) _.
rewrite -EFinD lee_fin.
have gamma_inv1 : 1 <= gamma^-1 by rewrite invf_ge1 // gp.
have gamma_square := real_power_exponent_order_above_one gamma_inv1 (andP beta_range).2.
have inverse_gamma_pos : 0 < gamma^-1 by rewrite invr_gt0.
rewrite (real_power_natural_positive_base inverse_gamma_pos 2) exprVn in gamma_square.
have v0 := real_power_nonnegative (fine (variation W)) power.
have N0 : (0 <= N%:R :> R) by rewrite ler0n.
have base0 : 0 <= N%:R / gamma^+2.
  by rewrite divr_ge0 // sqr_ge0.
have first_coefficient : (1 <= 4 * m%:R :> R).
  have compare := ler_wpM2l (ler0n R 4) m2.
  have numeric : (1 <= 4 * 2 :> R) by lra.
  exact (le_trans numeric compare).
have second_coefficient : (2 * m%:R <= 4 * m%:R :> R).
  by apply: ler_wpM2r; rewrite ?ler0n ?ler_nat.
have product_first := ler_wpM2r base0 first_coefficient.
have product_second := ler_wpM2r base0 second_coefficient.
have var_coefficient : N%:R * real_power gamma^-1 power <=
    4 * m%:R * N%:R / gamma^+2.
  apply: le_trans (ler_wpM2l N0 gamma_square) _.
  by move: product_first; rewrite mul1r !mulrA.
have tilt_coefficient : N%:R * ((2 * m%:R) / gamma^+2) <=
    4 * m%:R * N%:R / gamma^+2.
  have left : (2 * m%:R) * (N%:R / gamma^+2) =
      N%:R * ((2 * m%:R) / gamma^+2) by ring.
  have right : (4 * m%:R) * (N%:R / gamma^+2) =
      4 * m%:R * N%:R / gamma^+2 by ring.
  by rewrite left right in product_second.
rewrite mulrDr.
exact: lerD (ler_wpM2r v0 var_coefficient)
  (ler_wpM2r squared_W_nonnegative tilt_coefficient).
Qed.

End BadSetCoverMass.
