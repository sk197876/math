(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431.
    Select a radius with small boundary mass from the integrated
    slice inequality and the derivative of the root of ball mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground BoundaryRectifiabilityMonotone
  MeasureAlmostUP MeasureAlmostBasic MeasureUP MeasureBasic
  LebesgueScalarMeasure RealPower RealPowerNaturalHausdorff
  ExtendedRealOrderTopology RealCurveDerivativeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityRadius.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable k : nat.
Variable f : R -> R.
Variable s : R -> \bar R.
Hypothesis hNonnegative : forall r, 0 <= f r.
Hypothesis hMono : forall r t, r <= t -> f r <= f t.
Hypothesis hPositive : forall r, 0 < r -> 0 < f r.
Hypothesis hBand : forall a b c, a < b -> 0 < c ->
  measure_almost_everywhere_on L1 `]a,b[ [set r | (c%:E <= s r)%E] ->
  c * (b - a) <= f b - f a.
Local Notation root r := (real_power (f r) (k.+1%:R)^-1).

(** Source for [nu_boundary_density_small_radius]: use the real derivative
    of the root of ball mass in Federer 4.2.15, pp. 411--412. The
    integrated slice bound of 4.2.26, p. 429 replaces the ordinary
    pointwise slice inequality. The radius can be selected in any
    prescribed Lebesgue-conull family. *)
Lemma nu_boundary_density_small_radius (G : set R) delta c :
  measure_almost_everywhere L1 G -> 0 < delta -> 0 < c ->
  f delta < (c * delta) ^+ k.+1 ->
  exists r, 0 < r < delta /\ G r /\
    (s r <= (c * (k.+1%:R * root r ^+ k))%:E)%E.
Proof.
move=> hG hd hc hSmall.
pose g r := root r.
have hk : (0 : R) < k.+1%:R by rewrite ltr0n.
have hgEq r : g r ^+ k.+1 = f r.
  rewrite /g -real_power_natural_exponent ?real_power_nonnegative //.
  rewrite (real_power_positive_iterate (hNonnegative r)) ?invr_gt0 //.
  by rewrite mulVf ?pnatr_eq0 // real_power_one_exponent.
have hgMono r t : r <= t -> g r <= g t.
  move=> hrt; apply: (@real_power_monotone R (f r) (f t) _
    (@hNonnegative r) (@hMono r t hrt)).
  by rewrite invr_gt0.
have hgPos r : 0 < r -> 0 < g r.
  move=> hr.
  have hgr : 0 <= g r by exact: real_power_nonnegative.
  case: (ltP (0 : R) (g r))=> // hgr0.
  have ez : g r = 0 by apply/eqP; rewrite eq_le hgr0 hgr.
  have ef : f r = 0 by rewrite -hgEq ez exprS mul0r.
  by move: (@hPositive r hr); rewrite ef ltxx.
have hgSmall : g delta - g 0 < c * delta.
  apply: (@le_lt_trans _ _ (g delta)).
    by rewrite lerBlDr lerDl /g real_power_nonnegative.
  have hc0 : 0 <= c * delta by rewrite mulr_ge0 ?ltW.
  have hRoot : real_power ((c * delta)^+k.+1) (k.+1%:R)^-1 = c * delta.
    by rewrite -(real_power_natural_exponent k.+1 hc0) real_power_root_cancel.
  rewrite -hRoot /g; apply: (@real_power_strict_monotone R (f delta) _ _
    (@hNonnegative delta) hSmall).
  by rewrite invr_gt0.
have [r [v [/andP [hr hrd] [hGr [hDr hvc]]]]] :=
  monotone_derivative_below_slope hgMono hG hd hgSmall.
pose w := k.+1%:R * g r ^+ k.
have hw : 0 < w by rewrite /w mulr_gt0 ?exprn_gt0 ?hgPos.
pose a := c * w.
pose dv := v * w.
have ha : 0 < a by rewrite /a mulr_gt0.
have hv : dv < a by rewrite /dv /a ltr_pM2r.
have hDf : has_real_curve_derivative f r dv.
  have h := real_curve_power_derivative k.+1 hDr.
  have e : (fun x => g x ^+ k.+1) = f by apply: funext=> x; exact: hgEq.
  by rewrite e in h.
case: (pselect (exists t, 0 < t < delta /\ G t /\
    (s t <= (c * (k.+1%:R * root t ^+ k))%:E)%E))=> // hNone.
exfalso.
have hDiff : 0 < a - dv by rewrite subr_gt0.
have [b [hb hQ]] := hDf (a - dv) hDiff.
pose h := Num.min b (delta - r) / 2.
have hmin : 0 < Num.min b (delta - r) by rewrite lt_min hb subr_gt0.
have hh : 0 < h by rewrite /h divr_gt0.
have hhb : h < b.
  have hle : Num.min b (delta - r) <= b by rewrite ge_min lexx.
  rewrite /h; lra.
have hhr : r + h < delta.
  have hle : Num.min b (delta - r) <= delta - r by rewrite ge_min lexx orbT.
  rewrite /h; lra.
have hR : r < r + h by rewrite ltrDl.
have hAE : measure_almost_everywhere_on L1 `]r, r + h[
    [set t | (a%:E <= s t)%E].
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R)
    _ hG) => t hGt.
  move=> ht; have : t \in `]r, r + h[ := ht.
  rewrite in_itv /= => /andP [hrt hth].
  have ht0 : 0 < t := lt_trans hr hrt.
  have htd : t < delta := lt_trans hth hhr.
  have hlt : ((c * (k.+1%:R * root t ^+ k))%:E < s t)%E.
    rewrite ltNge; apply/negP=> hst; apply: hNone.
    by exists t; rewrite ht0 htd.
  apply: le_trans _ (ltW hlt).
  rewrite lee_fin /a /w.
  have hPow := lerXn2r k (ltW (@hgPos r hr)) (ltW (@hgPos t ht0))
    (@hgMono r t (ltW hrt)).
  exact: (ler_wpM2l (ltW hc) (ler_wpM2l (ltW hk) hPow)).
have hLower := @hBand r (r + h) a hR ha hAE.
have eR : r + h - r = h by lra.
rewrite eR in hLower.
have hLq : a <= (f (r + h) - f r) / h by rewrite ler_pdivlMr.
have := hQ h; rewrite gtr0_norm // hh /= => /(_ hhb).
rewrite ltr_norml=> /andP [_ hLt].
lra.
Qed.
End NuBoundaryDensityRadius.
