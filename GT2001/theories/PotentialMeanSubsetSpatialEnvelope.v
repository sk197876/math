(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). On each spatial slice, change variables along the
    segment from a measurable averaging subset. The envelope is
    integrated over the containing convex domain, as in Menne 6.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerConvex EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff RestrictedTotalLone
  RealSubsetIntegralGraph VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialMeanHomothety PotentialMeanTimeEnvelope.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSubsetSpatialEnvelope.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (U A : set T) (x : T) (dmax t : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation F y := (x+t*:(y-x)).
Local Notation V := ((fun y : T => F y) @` A).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem gt_7_16_mean_subset_spatial_envelope (f : T -> R) a b :
  measure_measurable Leb U -> is_inner_convex U -> U x -> A `<=` U ->
  0 < dmax -> 0 < t -> t <= 1 -> (forall y, A y -> NX (y-x) <= dmax) ->
  (forall z, 0 <= f z) ->
  is_measure_subset_integral Leb A (real_total_integrand (fun y : T => f (F y)*NX (y-x))) a%:E ->
  It (fun z => gt_7_16_mean_time_envelope n (NX (z-x)) dmax (f z) t) b ->
  `|a| <= b.
Proof.
move=> hUM convex hx A_U hdmax ht ht1 diameter hf hA hB.
pose G z := f z*(NX (z-x)*t^-1).
have eG : (fun y : T => G (F y)) = fun y : T => f (F y)*NX (y-x).
  apply: funext=> y.
  have e : F y-x = t*:(y-x) by rewrite addrAC subrr add0r.
  rewrite /G e inner_normZ (ger0_norm (ltW ht)).
  by rewrite [t*NX (y-x)*t^-1]mulrAC divff ?gt_eqF // mul1r.
have hIn : is_measure_subset_integral Leb A (real_total_integrand (fun y : T => G (F y))) a%:E.
  by rewrite eG.
have hOut := @gt_7_16_mean_homothety_integral R n A x t G a ht hIn.
pose g := total_scalar_cutoff V G.
have hOn z : V z -> g z = G z by move=> hz; rewrite /g total_scalar_cutoff_on.
have hOff z : ~ V z -> g z = 0 by move=> hz; rewrite /g total_scalar_cutoff_off.
have hFull := (@real_subset_integral_total R T Leb V G g _ hOn hOff).1 hOut.
have hV z : V z -> U z /\ NX (z-x) <= t*dmax.
  move=> [y Ay <-].
  split.
  - have h := @convex x y hx (@A_U y Ay) t (ltW ht) ht1.
    have same : F y = (1-t)*:x+t*:y by rewrite scalerBr addrA addrAC scalerBl scale1r.
    by rewrite same.
  have offset : F y-x = t*:(y-x) by rewrite addrAC subrr add0r.
  rewrite offset inner_normZ (ger0_norm (ltW ht)).
  exact: (@ler_wpM2l R t (ltW ht) _ _ (@diameter y Ay)).
have eCut : total_scalar_cutoff U g = g.
  apply: funext=> z; case: (pselect (U z))=> hz.
  - by rewrite total_scalar_cutoff_on.
  have hNZ : ~ V z by move=> hzv; exact: hz (@hV z hzv).1.
  by rewrite total_scalar_cutoff_off // hOff.
have hg : It g (t^+n*a).
  apply: (@restricted_real_integral_cutoff_iff R T Leb hLeb U g _ hUM).2.
  by rewrite eCut.
have hG := @real_total_integral_scale R T mu hm g _ ((t^+n)^-1) hg.
have hPow : t^+n != 0 by rewrite gt_eqF ?exprn_gt0.
rewrite mulrA (mulVf hPow) mul1r in hG.
have hDom z : `|(t^+n)^-1*g z| <= gt_7_16_mean_time_envelope n (NX (z-x)) dmax (f z) t.
  pose d := NX (z-x).
  have hd : 0 <= d := inner_norm_nonnegative hX _.
  have hPow0 : 0 <= (t^+n.+1)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  rewrite /gt_7_16_mean_time_envelope.
  case: (pselect (V z))=> hz.
  - have hRadius := (@hV z hz).2.
    have hP : (d/dmax <= t <= 1) by rewrite ler_pdivrMr // hRadius ht1.
    rewrite total_scalar_cutoff_on // hOn // /G -/d.
    have e : (t^+n)^-1*(f z*(d*t^-1)) = d*f z*(t^+n.+1)^-1.
      by rewrite exprS invfM; ring.
    by rewrite e ger0_norm // mulr_ge0 ?mulr_ge0.
  rewrite hOff // mulr0 normr0.
  case: (pselect (d/dmax <= t <= 1))=> htR.
  - by rewrite total_scalar_cutoff_on // ?mulr_ge0.
  by rewrite total_scalar_cutoff_off.
have [r0 [hr0 hR]] := @real_total_dominated_integral R T mu hm _ _ _ hG.1 hB hDom.
by rewrite (EFin_inj (measure_integral_unique hG hr0)).
Qed.
End MeanSubsetSpatialEnvelope.
