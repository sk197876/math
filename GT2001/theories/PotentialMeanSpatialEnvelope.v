(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). On each spatial slice, change variables along the
    segment and bound the image integrand by the distance cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff RestrictedTotalLone
  RealSubsetIntegralGraph VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialMeanHomothety PotentialMeanBall PotentialMeanTimeEnvelope.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSpatialEnvelope.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (x c : T) (r t : R).
Local Notation U := [set y : T | NX (y-c) < r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation F y := (x+t*:(y-x)).
Local Notation V := ((fun y : T => F y) @` U).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem gt_7_16_mean_spatial_envelope (f : T -> R) a b :
  measure_measurable Leb U -> U x -> 0 < r -> 0 < t -> t <= 1 ->
  (forall z, 0 <= f z) ->
  is_measure_subset_integral Leb U (real_total_integrand (fun y : T => f (F y)*NX (y-x))) a%:E ->
  It (fun z => gt_7_16_mean_time_envelope n (NX (z-x)) (2*r) (f z) t) b ->
  `|a| <= b.
Proof.
move=> hUM hx hr ht ht1 hf hA hB.
pose G z := f z*(NX (z-x)*t^-1).
have eG : (fun y : T => G (F y)) = fun y : T => f (F y)*NX (y-x).
  apply: funext=> y.
  have e : F y-x = t*:(y-x) by rewrite addrAC subrr add0r.
  rewrite /G e inner_normZ (ger0_norm (ltW ht)).
  by rewrite [t*NX (y-x)*t^-1]mulrAC divff ?gt_eqF // mul1r.
have hIn : is_measure_subset_integral Leb U (real_total_integrand (fun y : T => G (F y))) a%:E.
  by rewrite eG.
have hOut := @gt_7_16_mean_homothety_integral R n U x t G a ht hIn.
pose g := total_scalar_cutoff V G.
have hOn z : V z -> g z = G z by move=> hz; rewrite /g total_scalar_cutoff_on.
have hOff z : ~ V z -> g z = 0 by move=> hz; rewrite /g total_scalar_cutoff_off.
have hFull := (@real_subset_integral_total R T Leb V G g _ hOn hOff).1 hOut.
have hV := @gt_7_16_mean_ball_image R n c x r t hx ht ht1.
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
have hDom z : `|(t^+n)^-1*g z| <= gt_7_16_mean_time_envelope n (NX (z-x)) (2*r) (f z) t.
  pose d := NX (z-x).
  have hd : 0 <= d := inner_norm_nonnegative hX _.
  have hPow0 : 0 <= (t^+n.+1)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  rewrite /gt_7_16_mean_time_envelope.
  case: (pselect (V z))=> hz.
  - have hRadius := (@hV z hz).2.
    have hS : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
    have hP : (d/(2*r) <= t <= 1) by rewrite ler_pdivrMr // mulrC (ltW hRadius) ht1.
    rewrite total_scalar_cutoff_on // hOn // /G -/d.
    have e : (t^+n)^-1*(f z*(d*t^-1)) = d*f z*(t^+n.+1)^-1.
      by rewrite exprS invfM; ring.
    by rewrite e ger0_norm // mulr_ge0 ?mulr_ge0.
  rewrite hOff // mulr0 normr0.
  case: (pselect (d/(2*r) <= t <= 1))=> htR.
  - by rewrite total_scalar_cutoff_on // ?mulr_ge0.
  by rewrite total_scalar_cutoff_off.
have [r0 [hr0 hR]] := @real_total_dominated_integral R T mu hm _ _ _ hG.1 hB hDom.
by rewrite (EFin_inj (measure_integral_unique hG hr0)).
Qed.
End MeanSpatialEnvelope.
