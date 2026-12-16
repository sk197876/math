(** MK2, proofs of Lemma 8.2(r) and 8.2(u)(c), pp. 37–38. The covering
    argument of 8.2(r) for an arbitrary set of centres, each with a
    witnessing closed ball inside W of radius less than r: either the
    variation exceeds gamma times the weight to the power 1 - 1/m, or
    the tilt exceeds gamma' times the weight. The tilt is compared with
    the squared tilt by Hölder's inequality and 8.2(3) on the witnessing
    balls. In 8.2(u)(c) the tilt is taken with respect to the plane
    field Tan(Sigma, w(p(xi))) and gamma' = gamma/2. *)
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

Section Section8WitnessCoverMass.
Variables (R : realType) (n : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Ball := (@metric_closed_ball R X).
Local Notation p m := (1 - (m%:R : R)^-1).
Local Notation beta m := ((p m)^-1).

(** Source for [mk2_8_2_witness_cover_mass]: the two covering estimates
    of the proof of MK2, Lemma 8.2(r), p. 37, with arbitrary witnessing
    radii below r and tilt threshold gamma', as applied in the proof of
    8.2(u)(c), p. 38. Supporting lemma. *)
Theorem mk2_8_2_witness_cover_mass :
  exists N : nat, (0 < N)%N /\
  forall (m : nat) (mu variation tilt squared_tilt : set X -> \bar R)
         (A W : set X) (r gamma gamma' : R),
    (2 <= m)%N -> 0 < r -> 0 < gamma -> 0 < gamma' ->
    is_measure mu -> is_measure variation -> is_measure squared_tilt ->
    is_borel_regular_measure variation -> is_borel_regular_measure squared_tilt ->
    (mu W < +oo /\ variation W < +oo /\ squared_tilt W < +oo)%E ->
    (forall x, A x -> exists rho, 0 < rho < r /\ Ball x rho `<=` W /\
      (menne_variation_bad_ball mu variation m gamma x rho \/
       gamma' * fine (mu (Ball x rho)) < fine (tilt (Ball x rho)))) ->
    (forall x rho, A x -> 0 < rho < r -> Ball x rho `<=` W ->
      fine (tilt (Ball x rho))^+2 <=
        2 * m%:R * fine (mu (Ball x rho)) * fine (squared_tilt (Ball x rho))) ->
    (mu A <= (N%:R * (real_power gamma^-1 (beta m) *
        real_power (fine (variation W)) (beta m) +
      2 * m%:R / gamma'^+2 * fine (squared_tilt W)))%:E)%E.
Proof.
have [N [Np covers]] := @mk2_8_2_besicovitch_mass_bounds R n.
exists N; split=> //.
move=> m mu variation tilt squared_tilt A W r gamma gamma' dimension rp gp gp'
  hm hv hs hvreg hsreg [mW [vW sW]] witness holder.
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
have beta_one : 1 <= power.
  by rewrite /power -/exponent -div1r ler_pdivlMr // mul1r.
pose B1 := [set x | A x /\ exists rho, 0 < rho < r /\ Ball x rho `<=` W /\
  menne_variation_bad_ball mu variation m gamma x rho].
pose B2 := [set x | A x /\ exists rho, 0 < rho < r /\ Ball x rho `<=` W /\
  gamma'^+2 * fine (mu (Ball x rho)) <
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
  apply: (covers _ _ _ _ _ _ _ hm hv hvreg rp gamma_beta0 beta_one vW).
  move=> x [_ [rho [scale [sub bad]]]].
  have fin_m := mass_finite _ _ hm mW sub.
  have fin_v := mass_finite _ _ hv vW sub.
  have nonneg_m := finite_nonnegative _ _ hm fin_m.
  have nonneg_v := finite_nonnegative _ _ hv fin_v.
  exists rho; split=> //; split=> //.
  have bound : real_power (fine (mu (Ball x rho))) exponent <=
      fine (variation (Ball x rho))/gamma.
    by rewrite ler_pdivlMr // mulrC; exact: ltW bad.
  have power_bound := real_power_le_root nonneg_m
    (divr_ge0 nonneg_v (ltW gp)) pp.
  rewrite -(fineK fin_m) lee_fin.
  move: bound; rewrite power_bound real_power_division //.
  by rewrite -real_power_inverse_base // mulrC.
have cover2 : (mu B2 <= (N%:R * ((2 * m%:R)/(gamma'^+2)) *
    fine (squared_tilt W))%:E)%E.
  have gp2 : 0 < gamma'^+2 by rewrite exprn_gt0.
  have c2 : 0 <= (2 * m%:R)/(gamma'^+2) by rewrite divr_ge0 ?mulr_ge0 ?ler0n ?ltW.
  have bound : (mu B2 <= (N%:R * ((2 * m%:R)/(gamma'^+2)) *
      real_power (fine (squared_tilt W)) 1)%:E)%E.
    apply: (covers _ _ _ _ _ _ _ hm hs hsreg rp c2 (lexx _) sW).
    move=> x [_ [rho [scale [sub bad]]]].
    have fin_m := mass_finite _ _ hm mW sub.
    have fin_s := mass_finite _ _ hs sW sub.
    exists rho; split=> //; split=> //.
    rewrite -(fineK fin_m) lee_fin real_power_one_exponent;
      last exact: finite_nonnegative _ _ hs fin_s.
    have quotient : (2 * m%:R / gamma'^+2) * fine (squared_tilt (Ball x rho)) =
        (2 * m%:R * fine (squared_tilt (Ball x rho))) / gamma'^+2 by ring.
    by rewrite quotient ler_pdivlMr // (mulrC _ (gamma'^+2)); exact: ltW bad.
  by move: bound; rewrite (real_power_one_exponent squared_W_nonnegative).
have covered : A `<=` B1 `|` B2.
  move=> x at_A.
  have [rho [scale [sub bad]]] := witness x at_A.
  case: bad=> bad.
  - by left; split=> //; exists rho.
  - right; split=> //; exists rho; split=> //; split=> //.
    have m0 := finite_nonnegative _ _ hm (mass_finite _ _ hm mW sub).
    have gm0 := mulr_ge0 (ltW gp') m0.
    have tilt0 := le_lt_trans gm0 bad.
    have strict_sq : (gamma' * fine (mu (Ball x rho)))^+2 <
        fine (tilt (Ball x rho))^+2.
      by rewrite (ltr_sqr gm0 (ltW tilt0)); exact: bad.
    have weighted := lt_le_trans strict_sq (holder x rho at_A scale sub).
    rewrite exprMn in weighted.
    have mass_positive : 0 < fine (mu (Ball x rho)).
      rewrite ltNge; apply/negP=> mz.
      have mass_zero : fine (mu (Ball x rho)) = 0 by apply/eqP; rewrite eq_le mz m0.
      by move: weighted; rewrite mass_zero expr0n // ?mulr0 ?mul0r ltxx.
    have regroup_left : gamma'^+2 * fine (mu (Ball x rho))^+2 =
        (gamma'^+2 * fine (mu (Ball x rho))) * fine (mu (Ball x rho)) by ring.
    rewrite regroup_left (mulrAC (2 * m%:R)) in weighted.
    by move: weighted; rewrite ltr_pM2r.
have bound := le_trans (measure_mono hm covered) (@measure_union_le R X mu B1 B2 hm).
apply: le_trans bound _.
apply: le_trans (leeD cover1 cover2) _.
rewrite -EFinD lee_fin.
have regroup : N%:R * real_power gamma^-1 power * real_power (fine (variation W)) power +
    N%:R * (2 * m%:R / gamma'^+2) * fine (squared_tilt W) =
  N%:R * (real_power gamma^-1 power * real_power (fine (variation W)) power +
    2 * m%:R / gamma'^+2 * fine (squared_tilt W)) by ring.
by rewrite regroup.
Qed.

End Section8WitnessCoverMass.
