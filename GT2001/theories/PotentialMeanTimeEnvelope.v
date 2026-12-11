(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). The time integral above the lower distance cutoff
    is bounded by the order-one kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic EllipticEnergySums
  TotalScalarCutoff RealPower RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff.
From GT2001 Require Import PotentialMeanTimeWeight.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanTimeEnvelope.
Variable R : realType.
Variable n : nat.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation It f a := (is_measure_integral L1 (real_total_integrand f) a%:E).

Definition gt_7_16_mean_time_envelope (d s f : R) t :=
  total_scalar_cutoff ([set w : R | (d/s <= w <= 1)%R])
    (fun w => d*f*(w^+n.+1)^-1) t.

Lemma gt_7_16_mean_time_envelope_nonnegative (d s f t : R) :
  0 < s -> 0 <= d -> 0 <= f -> 0 <= gt_7_16_mean_time_envelope d s f t.
Proof.
move=> hs hd hf; rewrite /gt_7_16_mean_time_envelope.
case: (pselect (d/s <= t <= 1))=> hz.
- have ht := le_trans (divr_ge0 hd (ltW hs)) (andP hz).1.
  by rewrite total_scalar_cutoff_on // mulr_ge0 ?invr_ge0 ?exprn_ge0 ?mulr_ge0.
by rewrite total_scalar_cutoff_off.
Qed.

Lemma gt_7_16_mean_time_envelope_support (d s f : R) :
  0 <= d -> 0 < s ->
  total_scalar_cutoff [set t : R | t \in `[0,1]]
    (gt_7_16_mean_time_envelope d s f) = gt_7_16_mean_time_envelope d s f.
Proof.
move=> hd hs; apply: funext=> t.
case: (pselect ([set t : R | t \in `[0,1]] t))=> hI.
- by rewrite total_scalar_cutoff_on.
rewrite total_scalar_cutoff_off // /gt_7_16_mean_time_envelope.
symmetry; apply: total_scalar_cutoff_off=> /andP [hl hu].
apply: hI; change (t \in `[0,1]); rewrite in_itv.
change (0 <= t <= 1); by rewrite hu andbT (le_trans (divr_ge0 hd (ltW hs)) hl).
Qed.

Theorem gt_7_16_mean_time_envelope_integral (d s f : R) :
  (0 < n)%N -> 0 < s -> 0 <= d <= s -> 0 <= f ->
  exists a : R, It (gt_7_16_mean_time_envelope d s f) a /\
    a <= (s^+n/n%:R)*real_power d (1-n%:R)*f.
Proof.
move=> hn hs /andP [hd hds] hf.
case: (eqVneq d 0)=> [->|hd0].
- have e : gt_7_16_mean_time_envelope 0 s f = (fun _ => 0).
    apply: funext=> t.
    by rewrite /gt_7_16_mean_time_envelope /total_scalar_cutoff mul0r mul0r mul0r.
  rewrite e; exists 0; split; first exact: (@elliptic_zero_total_integral R R L1 hL1).
  exact: mulr_ge0 (mulr_ge0 (divr_ge0 (exprn_ge0 _ (ltW hs)) (@ler0n R n))
    (real_power_nonnegative _ _)) hf.
pose a := d/s.
have hdP : 0 < d by rewrite lt_neqAle eq_sym hd0 hd.
have ha : 0 < a by rewrite /a divr_gt0.
have ha1 : a <= 1 by rewrite /a ler_pdivrMr // mul1r.
have hPower := @gt_7_16_mean_time_weight R n a hn ha ha1.
pose J := [set w : R | a <= w <= 1].
have eJ : J = [set w : R | w \in `[a,1]].
  by apply/seteqP; split=> z; rewrite /mkset in_itv.
pose p (t : R) := (t^+n.+1)^-1.
pose g t := total_scalar_cutoff J p t.
have hOn t : J t -> g t = p t by move=> ht; rewrite /g total_scalar_cutoff_on.
have hOff t : ~ J t -> g t = 0 by move=> ht; rewrite /g total_scalar_cutoff_off.
have hP : is_measure_subset_integral L1 J (real_total_integrand p)
    ((a^+n)^-1/n%:R-1/n%:R)%:E by rewrite eJ.
have hg := (@real_subset_integral_total R R L1 J p g _ hOn hOff).1 hP.
have hInt := @real_total_integral_scale R R L1 hL1 _ _ (d*f) hg.
have eF : gt_7_16_mean_time_envelope d s f = fun t => d*f*g t.
  by apply: funext=> t; rewrite /gt_7_16_mean_time_envelope /g /p /J /a total_scalar_cutoff_scale.
rewrite eF.
exists (d*f*((a^+n)^-1/n%:R-1/n%:R)); split=> //.
have hC : 0 <= d*f by rewrite mulr_ge0.
have hU : (a^+n)^-1/n%:R-1/n%:R <= (a^+n)^-1/n%:R.
  by rewrite lerBlDr lerDl divr_ge0 ?ler0n ?ler01.
apply: le_trans (@ler_wpM2l R (d*f) hC _ _ hU) _.
have eP : real_power d (1-n%:R) = d*(d^+n)^-1.
  rewrite (@real_power_add_exponents_positive R d 1 (-n%:R) hdP).
  by rewrite real_power_one_exponent ?ltW // real_power_negative_exponent ?real_power_natural_exponent ?ltW.
have eA : (a^+n)^-1 = s^+n*(d^+n)^-1.
  have eS : ((s^-1)^+n)^-1 = s^+n by rewrite -exprVn invrK.
  by rewrite /a exprMn invfM eS mulrC.
rewrite eP eA.
have e : d*f*(s^+n*(d^+n)^-1/n%:R) = (s^+n/n%:R)*(d*(d^+n)^-1)*f by ring.
by rewrite e.
Qed.
End MeanTimeEnvelope.
