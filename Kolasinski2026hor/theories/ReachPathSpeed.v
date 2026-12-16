(** MK2, Corollary 3.17. A shortest Lipschitz path on [0,1]
    whose Lipschitz constant is its length has constant speed
    almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  RealMetricBackground CurveVariationUP CurveArcLength LipschitzCurveVariation
  LipschitzUP LipschitzCurveAbsoluteContinuity EuclideanCurveDifferentiability
  NormedCurveDerivativeUP NormedBVVariationDerivative RealCurveDerivativeUP
  LebesgueScalarMeasure MeasureAlmostUP MeasureAlmostBasic TangentConeBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachPathSpeed.
Variables (R : realType).
Local Notation U := (real_line_metric R).

Lemma mk2_path_arc_length_affine (Y : metricType R) (f : U -> Y) (d : R) :
  (forall s t, mdist (f s) (f t) <= d * `|s-t|) -> fine (curve_variation f 0 1)=d ->
  forall t : R, 0 <= t <= 1 -> arc_length f t=d*t.
Proof.
move=> hLip hLength t /andP [ht0 ht1].
have hFin := @lipschitz_curve_locally_finite_variation R Y f d hLip.
have hS0 := @arc_length_zero R Y f.
have hS1 : arc_length f 1=d by rewrite /arc_length ler01.
have hLeft := @lipschitz_curve_variation_bound R Y f d 0 t hLip.
have hRight := @lipschitz_curve_variation_bound R Y f d t 1 hLip.
rewrite -(@arc_length_increment R Y f hFin 0 t ht0) hS0 !subr0 lee_fin in hLeft.
rewrite -(@arc_length_increment R Y f hFin t 1 ht1) hS1 lee_fin in hRight.
lra.
Qed.

Lemma mk2_path_arc_length_derivative (Y : metricType R) (f : U -> Y) (d t : R) :
  (forall u, 0 <= u <= 1 -> arc_length f u=d*u) -> 0 < t < 1 ->
  has_real_curve_derivative (arc_length f) t d.
Proof.
move=> hAffine /andP [ht0 ht1] eps hep.
pose delta := Num.min t (1-t).
have hDelta : 0 < delta by rewrite /delta lt_min ht0 subr_gt0.
exists delta; split; first exact hDelta.
move=> h /andP [hh0 hh].
have /andP [hH1 hH2] : -delta < h < delta by rewrite -ltr_norml.
have hLo : delta <= t := real_minimum_left_bound _ _.
have hHi : delta <= 1-t := real_minimum_right_bound _ _.
have hAt : 0<=t<=1 by rewrite (ltW ht0) (ltW ht1).
have hAtH : 0 <= t+h <= 1.
  apply/andP; split.
  - have hNeg : -t <= -delta by rewrite lerN2.
    have hhL := le_lt_trans hNeg hH1.
    by rewrite addrC -lerBlDr sub0r; exact: ltW hhL.
  - have hhU := lt_le_trans hH2 hHi.
    by rewrite addrC -lerBrDr; exact: ltW hhU.
rewrite (hAffine (t+h) hAtH) (hAffine t hAt).
rewrite mulrDr addrAC subrr add0r mulfK ?subrr ?normr0 //.
by rewrite -normr_eq0 gt_eqF.
Qed.

Lemma mk2_minimising_path_constant_speed n
    (f : U -> inner_metric_space (@euclidean_inner_productP R n)) (d : R) :
  @is_metric_lipschitz_bound R [the metricType R of U]
    [the metricType R of inner_metric_space (@euclidean_inner_productP R n)] setT f d ->
  fine (curve_variation f 0 1)=d ->
  measure_almost_everywhere_on (@lebesgue_scalar_measure R) (`]0,1[ : set U)
    [set t | exists v : R_n R n,
      has_normed_curve_derivative (inner_norm (@euclidean_inner_productP R n)) f t v /\
      inner_norm (@euclidean_inner_productP R n) v=d].
Proof.
move=> hL hLength.
pose hP := @euclidean_inner_productP R n.
pose N := inner_norm hP.
pose hN := inner_norm_real_norm hP.
pose g (x:U) : real_norm_metric_space hN := f x.
have hLip s t : mdist (g s) (g t)<=d * `|s-t|.
  exact (hL.2 s t Logic.I Logic.I).
have hFin := @lipschitz_curve_locally_finite_variation R [the metricType R of real_norm_metric_space hN] g d hLip.
have hExists := euclidean_absolute_continuous_derivative_almost (metric_lipschitz_curve_locally_absolute_continuous hL).
have hBoth := @normed_bv_variation_derivative_ae R (R_n R n) N hN g hFin hExists.
have hDer t : 0<t<1 -> has_real_curve_derivative (arc_length g) t d.
  apply: mk2_path_arc_length_derivative.
  exact: (@mk2_path_arc_length_affine _ g d hLip hLength).
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hBoth)=> t [v [hv [hS _]]] ht.
exists v; split; first exact hv.
exact: (@punctured_real_limit_unique R _ _ _ hS (hDer t ht)).
Qed.
End ReachPathSpeed.
