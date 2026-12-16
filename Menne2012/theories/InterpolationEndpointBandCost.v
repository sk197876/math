(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    The truncation on [a,2a] is constant equal to a above
    2a. Its weak potential estimate bounds that superlevel
    measure in terms of the integral of the band gradient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanLebesgueDimensions EuclideanBallVolume
  RealPower MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP.
From Menne2012 Require Import InterpolationWeakDerivativeBand InterpolationWeakPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointBandCost.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U : set X) (u : X -> R) (a c M mass : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation clipped := (@menne_6_1_band R m a (2*a) u).

Theorem menne_6_1_endpoint_band_weak_cost :
  (1 < m)%N -> 0 < a -> 0 < c -> 0 <= M -> mu [set x | 2*a < u x] = mass%:E ->
  (forall t : R, 0 < t -> (mu [set x | ((2*c)*t < `|clipped x|)%R] <= (K*real_power (M/t) q)%:E)%E) ->
  a*real_power mass q^-1 <= (4*c*real_power K q^-1)*M.
Proof.
move=> dim a0 c0 M0 volume weak.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have m0 := lt_trans ltr01 m1.
have q0 : 0 < q by rewrite divr_gt0 // subr_gt0.
have K0 : 0 <= K by rewrite mulr_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R m).2.
have mass0 : 0 <= mass.
  by have h := @measure_nonnegative R X mu measure_mu [set x | 2*a < u x]; rewrite volume lee_fin in h.
pose t := a/(4*c).
have t0 : 0 < t by rewrite /t divr_gt0 ?mulr_gt0 ?ltr0n.
have threshold : (2*c)*t = a/2.
  rewrite /t; field; by rewrite gt_eqF ?pnatr_eq0.
have inside : [set x | 2*a < u x] `<=` [set x | (2*c)*t < `|clipped x|].
  move=> x above.
  have ab : a <= 2*a by rewrite mulr_natl mulr2n lerDl ltW.
  have plateau := @menne_6_1_band_top R m a (2*a) u x ab (ltW above).
  have identity : 2*a-a = a by ring.
  rewrite /mkset threshold plateau identity (gtr0_norm a0) ltr_pdivrMr ?ltr0n //.
  by rewrite -[ltLHS]mulr1 ltr_pM2l // ltr1n.
have bound := le_trans (@measure_mono R X mu measure_mu _ _ inside) (weak t t0).
rewrite volume lee_fin in bound.
have cost := @menne_6_1_weak_level_bound R q K M c t mass q0 K0 M0 (ltW c0) t0 mass0 bound.
rewrite threshold in cost.
have h := @ler_wpM2l R 2 (@ler0n R 2) _ _ cost.
have half_cancel : 2*(a/2*real_power mass q^-1) = a*real_power mass q^-1.
  rewrite mulrA [2*(a/2)]mulrC divfK ?pnatr_eq0 //.
have regroup : 2*((2*c*real_power K q^-1)*M) = (4*c*real_power K q^-1)*M by ring.
by rewrite half_cancel regroup in h.
Qed.

End InterpolationEndpointBandCost.
