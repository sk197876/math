(** Menne (2013), Theorem 3.4, pp. 723–724. Apply the covering
    reduction to the restricted Lebesgue norm of a gradient length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction
  RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From Menne2013 Require Import InteriorAbsorption InteriorGradientMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorGradientAbsorption.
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

Theorem menne_3_4_gradient_absorption (k C : R) :
  1 <= p -> 0 < k -> 0 < C ->
  exists epsilon Gamma : R, 0 < epsilon /\ 0 < Gamma /\
  forall (a : X) (r : R) (F : X -> R) delta A T,
    0 < r -> 0 <= delta <= epsilon -> 0 <= A -> 0 <= T ->
    total_scalar_lp (mu a r) p%:E F -> (forall x, 0 <= F x) ->
    (forall b s, 0 < s <= r -> B b s `<=` B a r ->
      real_power s k*len b (s/2) F <= C*(delta*(real_power s k*len b s F)+A+real_power s k*T)) ->
    len a (r/2) F <= Gamma*(real_power r (-k)*A+T).
Proof.
move=> hp hk hC.
have [epsilon [Gamma [he [hGamma hAbs]]]] := @menne_3_4_interior_absorption R m k C hk hC.
exists epsilon,Gamma; split=> //; split=> //.
move=> a r F delta A T hr hDelta hA hT hF hF0 hLocal.
pose S := @menne_3_4_gradient_norm_envelope R X (mu a r) p F.
have hMeas b s : measure_measurable (mu a r) (B b s).
  exact: (@measure_restrict_measurable R X Leb (B a r) (B b s) (@gt_ball_lebesgue_measurable R m b s)).
have hR b s : B b s `<=` B a r -> measure_restrict (mu a r) (B b s) = mu b s.
  move=> hSub; apply: funext=> E; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split; first by move=> x [_ hx].
  by move=> x [hx hE]; split; [exact: hSub|split].
have hEq b s : B b s `<=` B a r -> S (B b s) = len b s F.
  move=> hSub.
  rewrite - (hR b s hSub).
  exact: (@menne_3_4_gradient_norm_envelope_measurable R X (mu a r) (hm a r) p hp F hF hF0 _ (hMeas b s)).
have hHalf b s : 0 < s -> B b (s/2) `<=` B b s.
  move=> hs x hx; apply: lt_le_trans hx _.
  by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hB : B a (r/2) `<=` B a r := hHalf a r hr.
rewrite -(hEq a (r/2) hB).
apply: (hAbs a r S delta A T hr hDelta hA hT).
- move=> U _.
  rewrite /S.
  exact (@menne_3_4_gradient_norm_envelope_nonnegative R X (mu a r) (hm a r) p hp F hF U).
- move=> U V hUV _; exact: (@menne_3_4_gradient_norm_envelope_monotone R X (mu a r) (hm a r) p hp F hF U V hUV).
- move=> J xs s b t hU hX1 hCov.
  rewrite (hEq b t hU).
  under eq_bigr do rewrite hEq //.
  rewrite -(hR b t hU).
  under eq_bigr do rewrite -hR //.
  exact: (@menne_3_4_gradient_norm_finite_cover R X (mu a r) (hm a r) p hp F hF hF0
    J (fun i => B (xs i) s) (B b t) (hMeas _ _) (fun i => hMeas _ _) hCov).
move=> b s hs hSub.
rewrite (hEq b s hSub) (hEq b (s/2) (subset_trans (hHalf b s (andP hs).1) hSub)).
exact: hLocal.
Qed.
End InteriorGradientAbsorption.
