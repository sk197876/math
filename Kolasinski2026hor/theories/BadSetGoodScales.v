(** MK2, Lemma 8.2(q). Compare the centred masses at rho/2
    and 2 rho, and use the inclusions through the displaced
    closed ball to rule out both bad-ball inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import MetricClosedBalls MeasureUP MeasureBasic RealPower
  RealPowerExponentOrder.
From Menne2012 Require Import ApproximationBadSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadSetGoodScales.
Variables (R : realType) (X : metricType R).
Variables (o : X) (m : nat) (r gamma : R).
Variables (mu variation tilt : set X -> \bar R).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation mass measure x t := (fine (measure (Ball x t))).
Local Notation K := ((4 : R)^+m.+1).
Local Notation exponent := (1 - (m%:R : R)^-1).

Local Lemma closed_ball_mass_mono (nu : set X -> \bar R) x y a b :
  is_measure nu -> (nu (Ball y b) < +oo)%E ->
  Ball x a `<=` Ball y b -> mass nu x a <= mass nu y b.
Proof.
move=> hnu finite_big sub.
have monotone := measure_mono hnu sub.
have fbig : nu (Ball y b) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hnu _)).
have fsmall : nu (Ball x a) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hnu _)).
  exact: le_lt_trans monotone finite_big.
by rewrite -lee_fin (fineK fsmall) (fineK fbig).
Qed.

Local Lemma closed_ball_comparison z rho :
  0 < rho -> 2 * mdist o z <= rho ->
  let t := mdist o z in
  Ball o (rho/2) `<=` Ball o (rho-t) /\
  Ball o (rho-t) `<=` Ball z rho /\
  Ball z rho `<=` Ball o (rho+t) /\
  Ball o (rho+t) `<=` Ball o (2*rho).
Proof.
move=> hr hscale.
have ht := mdist_ge0 o z.
split.
- move=> y hy; change (is_true (mdist o y <= rho/2)) in hy.
  change (mdist o y <= rho - mdist o z); lra.
split.
- move=> y hy; change (is_true (mdist o y <= rho - mdist o z)) in hy.
  change (mdist z y <= rho).
  have tri := metric_triangle z o y; rewrite (metric_sym z o) in tri.
  lra.
split.
- move=> y hy; change (is_true (mdist z y <= rho)) in hy.
  change (mdist o y <= rho + mdist o z).
  have tri := metric_triangle o z y; lra.
- move=> y hy; change (is_true (mdist o y <= rho + mdist o z)) in hy.
  change (mdist o y <= 2 * rho); lra.
Qed.

Local Lemma power_at_most_base (x p : R) :
  1 <= x -> p <= 1 -> real_power x p <= x.
Proof.
move=> hx hp.
have bound := real_power_exponent_order_above_one hx hp.
by rewrite real_power_one_exponent ?(le_trans ler01 hx) in bound.
Qed.

Hypotheses (hmu : is_measure mu) (hvar : is_measure variation)
  (htilt : is_measure tilt).
Hypothesis centred_finite : forall t, 0 < t < 4*r ->
  (mu (Ball o t) < +oo)%E /\ (variation (Ball o t) < +oo)%E /\
  (tilt (Ball o t) < +oo)%E.
Hypotheses (hm : (2 <= m)%N) (hr : 0 < r) (hg : 0 < gamma).
Variable normalization : R.
Hypothesis positive_normalization : 0 < normalization.

Hypothesis centred_mass : forall t, 0 < t < 4*r ->
  (1-1/2) * (normalization * t^+m) <= mass mu o t /\
  mass mu o t <= (1+1/2) * (normalization * t^+m).
Hypothesis centred_variation : forall t, 0 < t < 4*r ->
  mass variation o t < (gamma / K) * real_power (mass mu o t) exponent.
Hypothesis centred_tilt : forall t, 0 < t < 4*r ->
  mass tilt o t < (gamma / K) * mass mu o t.

Theorem mk2_8_2_q_large_scale z rho :
  Ball o (2*r) z -> 0 < rho < 2*r -> 2 * mdist o z <= rho ->
  mass variation z rho < gamma * real_power (mass mu z rho) exponent /\
  mass tilt z rho < gamma * mass mu z rho.
Proof.
move=> hz /andP [hrho hrmax] radius_bound.
have [near0 [near_z [far0 far_z]]] := closed_ball_comparison hrho radius_bound.
have small_rho : 0 < rho/2 < 4*r by apply/andP; split; lra.
have large_rho : 0 < 2*rho < 4*r by apply/andP; split; lra.
have p_gt : 0 < exponent.
  have m_gt : 1 < (m%:R : R).
    by change (1%:R < (m%:R : R)); rewrite ltr_nat.
  by rewrite subr_gt0 invf_lt1 ?(lt_trans ltr01 m_gt).
have p_le : exponent <= 1.
  have : 0 <= (m%:R : R)^-1 by rewrite invr_ge0 ler0n.
  lra.
have K_ge : 1 <= K by apply: exprn_ege1; rewrite ler1n.
have K_pos := lt_le_trans ltr01 K_ge.
have mass_nonnegative : 0 <= mass mu z rho :=
  fine_ge0 (measure_nonnegative hmu _).
have near := subset_trans near0 near_z.
have far := subset_trans far0 far_z.
have [large_mass [large_variation large_tilt]] := centred_finite large_rho.
have mass_z_finite := le_lt_trans (measure_mono hmu far) large_mass.
have lower_mu := (centred_mass small_rho).1.
have upper_mu := (centred_mass large_rho).2.
have radius_power : (2*rho)^+m = (4:R)^+m * (rho/2)^+m.
  rewrite -exprMn; congr (_ ^+ m); lra.
have factor_nonnegative : 0 <= normalization * (rho/2)^+m.
  by apply: mulr_ge0; [exact: ltW positive_normalization | apply: exprn_ge0; lra].
have factor_mu : mass mu o (2*rho) <= K * mass mu z rho.
  apply: le_trans upper_mu _.
  have hsmall := @closed_ball_mass_mono mu o z (rho/2) rho hmu
    mass_z_finite near.
  apply: le_trans _ (ler_wpM2l (ltW K_pos) (le_trans lower_mu hsmall)).
  rewrite radius_power exprS.
  have le_three : (1 + 1/2 : R) <= 4 * (1 - 1/2) by lra.
  have hprod := ler_wpM2r (exprn_ge0 m (ler0n R 4)) le_three.
  have le_prod := ler_wpM2r factor_nonnegative hprod.
  have left_factor :
      (1+1/2) * (normalization * ((4:R)^+m * (rho/2)^+m)) =
      ((1+1/2) * (4:R)^+m) * (normalization * (rho/2)^+m) by ring.
  have right_factor :
      (4 * (4:R)^+m) * ((1-1/2) * (normalization * (rho/2)^+m)) =
      ((4 * (1-1/2)) * (4:R)^+m) * (normalization * (rho/2)^+m) by ring.
  by rewrite left_factor right_factor.
have scale_pos : 0 <= gamma / K by rewrite divr_ge0 ?ltW.
have product_scale : (gamma / K) * K = gamma by rewrite divfK ?gt_eqF.
have left_var := @closed_ball_mass_mono variation z o rho (2*rho) hvar
  large_variation far.
have left_tilt := @closed_ball_mass_mono tilt z o rho (2*rho) htilt
  large_tilt far.
split.
- apply: lt_le_trans (le_lt_trans left_var (centred_variation large_rho)) _.
  apply: le_trans (ler_wpM2l scale_pos
    (real_power_monotone
      (fine_ge0 (measure_nonnegative hmu _))
      factor_mu p_gt)) _.
  rewrite (real_power_product exponent (ltW K_pos) mass_nonnegative) mulrA.
  have coefficient_bound := ler_wpM2l scale_pos (power_at_most_base K_ge p_le).
  rewrite product_scale in coefficient_bound.
  exact: (ler_wpM2r (real_power_nonnegative _ _) coefficient_bound).
- apply: lt_le_trans (le_lt_trans left_tilt (centred_tilt large_rho)) _.
  apply: le_trans (ler_wpM2l scale_pos factor_mu) _.
  by rewrite mulrA product_scale.
Qed.

Theorem mk2_8_2_q_bad_radius (cylinder : set X) s :
  0 < s < 2*r ->
  menne_approximation_bad_set mu variation tilt m cylinder r gamma `&` Ball o s
  = menne_approximation_bad_set mu variation tilt m cylinder (Num.min s r) gamma
    `&` Ball o s.
Proof.
move=> hs; apply/seteqP; split=> z.
- move=> [[hc [hd [rho [scale bad]]]] hz].
  have small : rho < 2 * mdist o z.
    rewrite ltNge; apply/negP=> large.
    have z_in : Ball o (2*r) z := le_trans hz (ltW (andP hs).2).
    have [vgood tgood] := mk2_8_2_q_large_scale z_in scale large.
    case: bad=> worse.
    + by move: worse; rewrite /menne_variation_bad_ball ltNge (ltW vgood).
    + by move: worse; rewrite /menne_tilt_bad_ball ltNge (ltW tgood).
  split=> //; split=> //; split=> //; exists rho; split=> //.
  apply/andP; split; first exact: (andP scale).1.
  rewrite minr_pMr ?ler0n // lt_min (andP scale).2 andbT.
  exact: lt_le_trans small (ler_wpM2l (ler0n R 2) hz).
- move=> [[hc [hd [rho [scale bad]]]] hz].
  split=> //; split=> //; split=> //; exists rho; split=> //.
  have /andP [positive_rho upper_rho] := scale.
  apply/andP; split=> //.
  by move: upper_rho; rewrite minr_pMr ?ler0n // lt_min=> /andP [_ bound].
Qed.

End BadSetGoodScales.
