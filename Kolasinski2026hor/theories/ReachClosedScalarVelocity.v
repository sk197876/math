(** MK2, Corollary 3.17. The continuous representative
    of a scalar velocity also gives the first-order
    remainder estimate for increments towards the
    interior at either endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureSubsetIntegral SummableRealFunctionUP RealCurveDerivativeUP.
From MK2 Require Import ReachScalarPrimitive ReachContinuousVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClosedScalarVelocity.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation Interval a b := (`[a,b] : set U).

Lemma mk2_closed_scalar_velocity_error (f v:U->R) (L : R) x :
  0<=L -> (forall s t, `|f s-f t|<=L*`|s-t|) ->
  measure_almost_everywhere_on mu (Interval 0 1)
    [set t | has_real_curve_derivative f t (v t)] ->
  0<=x<=1 ->
  (forall e : R, 0<e -> exists r : R, 0<r /\
    forall y : U, 0<=y<=1 -> `|y-x|<r -> `|v y-v x|<e) ->
  forall e : R, 0<e -> exists r : R, 0<r /\
    forall y : U, 0<=y<=1 -> `|y-x|<r ->
    `|f y-f x-v x*(y-x)| <= e*`|y-x|.
Proof.
move=> hL hLip hDer /andP [hx0 hx1] hC eps he.
have [r [hr hNear]] := hC eps he.
exists r; split=> // y /andP [hy0 hy1] hy.
have hStep a b (hab : a<b) (ha : 0<=a) (hb : b<=1)
    (hNearAB : forall t, a<=t<=b -> `|t-x|<r) :
    `|f b-f a-v x*(b-a)|<=eps*(b-a).
  have hSub : Interval a b `<=` Interval 0 1.
    move=> t; rewrite /= !in_itv /= => /andP [hat htb].
    by rewrite (le_trans ha hat) (le_trans htb hb).
  have hDa : measure_almost_everywhere_on mu (Interval a b)
      [set t | has_real_curve_derivative f t (v t)].
    apply: (@measure_null_subset R U mu hm _ _ _ hDer)=> t [hIn hNo].
    exact (conj (hSub t hIn) hNo).
  have hB : measure_almost_everywhere_on mu (Interval a b)
      [set t | v x-eps<=v t<=v x+eps].
    apply/(measure_almost_everywhere_on_implication _ _ _).
    apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> t _ ht.
    have hAB : a<=t<=b := ht.
    have h := hNear t (hSub t ht) (hNearAB t hAB).
    move: h; rewrite ltr_norml=> /andP [h1 h2].
    apply/andP; split; lra.
  have hInt := mk2_lipschitz_curve_integral_of_velocity hL hLip hab hDa.
  have /andP [hLo hHi] := mk2_interval_integral_bound (ltW hab) hInt hB.
  rewrite ler_norml; apply/andP; split; lra.
case: (ltgtP x y)=> [hxy | hyx | ->].
- have hN0 : 0<=y-x by rewrite subr_ge0; exact: ltW hxy.
  rewrite (ger0_norm hN0).
  apply: hStep hxy hx0 hy1 _=> t /andP [ht0 ht1].
  have hT : 0<=t-x by rewrite subr_ge0.
  apply: le_lt_trans _ hy.
  by rewrite !ger0_norm // lerD2r.
- have hN0 : y-x<=0 by rewrite subr_le0; exact: ltW hyx.
  rewrite (ler0_norm hN0) opprB.
  have heq : f y-f x-v x*(y-x)=-(f x-f y-v x*(x-y)).
    by ring.
  rewrite heq normrN.
  apply: hStep hyx hy0 hx1 _=> t /andP [ht0 ht1].
  have hT : t-x<=0 by rewrite subr_le0.
  apply: le_lt_trans _ hy.
  by rewrite !ler0_norm // !opprB lerD2l lerN2.
- by rewrite !subrr !mulr0 subr0 !normr0 ?mulr0.
Qed.
End ReachClosedScalarVelocity.
