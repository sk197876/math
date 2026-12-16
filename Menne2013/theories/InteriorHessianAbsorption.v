(** Menne (2013), Lemma 3.6, p. 725. Apply Simon's
    absorption lemma to the Lp norm of the Hessian length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction
  RealPower RealPowerContinuity TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From Simon1997 Require Import BallAbsorption.
From Menne2013 Require Import InteriorGradientMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHessianAbsorption.
Variables (R : realType) (m : nat) (p : R).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation X := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : X | N (x-a) < r].
Local Notation mu a r := (measure_restrict Leb (B a r)).
Local Notation hm a r := (measure_restrict_is_measure hLeb (B a r)).
Local Notation len a r := (finite_total_scalar_lp_norm (mu a r) p%:E).

Theorem menne_3_6_hessian_absorption (k : R) :
  1 <= p -> 0 < k ->
  exists epsilon Gamma : R, 0 < epsilon /\ 0 < Gamma /\
  forall (a : X) (r : R) (F : X -> R) delta E,
    0 < r -> 0 <= delta <= epsilon -> 0 <= E ->
    total_scalar_lp (mu a r) p%:E F -> (forall x, 0 <= F x) ->
    (forall b s, 0 < s <= r -> B b s `<=` B a r ->
      real_power s k*len b (s/4) F <= delta*(real_power s k*len b s F)+E) ->
    len a (r/2) F <= Gamma*real_power r (-k)*E.
Proof.
move=> hp hk.
have ht : 0 < (1/4:R) <= 1/2 by apply/andP; split; lra.
have [epsilon [Gamma [he [hGamma hAbs]]]] := @simon_4_ball_half_absorption R m (1/4) k ht hk.
exists epsilon,Gamma; split; first exact (andP he).1.
split; first exact hGamma.
move=> a r F delta E hr hDelta hE hF hF0 hLocal.
pose S := @menne_3_4_gradient_norm_envelope R X (mu a r) p F.
have hMeas b s : measure_measurable (mu a r) (B b s).
  exact: (@measure_restrict_measurable R X Leb (B a r) (B b s) (@gt_ball_lebesgue_measurable R m b s)).
have hR b s : B b s `<=` B a r -> measure_restrict (mu a r) (B b s) = mu b s.
  move=> hSub; apply: funext=> Z; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split; first by move=> x [_ hx].
  by move=> x [hx hxZ]; split; [exact: hSub|split].
have hEq b s : B b s `<=` B a r -> S (B b s) = len b s F.
  move=> hSub.
  rewrite - (hR b s hSub).
  exact: (@menne_3_4_gradient_norm_envelope_measurable R X (mu a r) (hm a r) p hp F hF hF0 _ (hMeas b s)).
have hHalf b s : 0 < s -> B b (s/2) `<=` B b s.
  move=> hs x hx; apply: lt_le_trans hx _.
  by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hQuarter b s : 0 < s -> B b (s/4) `<=` B b s.
  move=> hs x hx; apply: lt_le_trans hx _.
  by lra.
have hB : B a (r/2) `<=` B a r := hHalf a r hr.
have hObtain : real_power r k*S (B a (r/2)) <= Gamma*E.
  apply: (@hAbs (B a r) r S delta E hDelta hE).
  - move=> U _; exact: (@menne_3_4_gradient_norm_envelope_nonnegative R X
      (mu a r) (hm a r) p hp F hF U).
  - move=> U V hUV _; exact: (@menne_3_4_gradient_norm_envelope_monotone R X
      (mu a r) (hm a r) p hp F hF U V hUV).
  - move=> J xs s b t hU hX1 hCov.
    rewrite (hEq b t hU).
    under eq_bigr do rewrite hEq //.
    rewrite -(hR b t hU).
    under eq_bigr do rewrite -hR //.
    exact: (@menne_3_4_gradient_norm_finite_cover R X (mu a r) (hm a r) p hp F hF hF0
      J (fun i => B (xs i) s) (B b t) (hMeas _ _) (fun i => hMeas _ _) hCov).
  - move=> b s hs hSub.
    have e : (1/4:R)*s=s/4 by ring.
    rewrite e (hEq b s hSub) (hEq b (s/4) (subset_trans (hQuarter b s (andP hs).1) hSub)).
    exact: hLocal.
  - by rewrite hr lexx.
  by move=> x.
rewrite (hEq a (r/2) hB) in hObtain.
have hPow := real_power_strictly_positive k hr.
have hInv : 0 < (real_power r k)^-1 by rewrite invr_gt0.
have h := ler_wpM2l (ltW hInv) hObtain.
have eLeft : (real_power r k)^-1*(real_power r k*len a (r/2) F)=len a (r/2) F.
  by rewrite mulrA mulVf ?gt_eqF ?mul1r.
have eRight : (real_power r k)^-1*(Gamma*E)=Gamma*(real_power r k)^-1*E by ring.
rewrite eLeft eRight in h.
by rewrite (real_power_negative_exponent _ hr).
Qed.
End InteriorHessianAbsorption.
