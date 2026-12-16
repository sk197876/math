(** OpenAI (2026), Lemma 2.7. Smooth one-sided tests of a
    linear function of height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile AllardImageVarifoldMaps.
From Federer Require Import CompactMaximum ProductInnerDifferential.
From OpenAI2026aer Require Import InwardCalculus MeanCutoff ScalarOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothHalfline.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).

(** Source for [aer_unit_transition]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The derivative vanishes
    outside the transition interval. *)
Lemma aer_unit_transition :
  exists (C : R) (f df : R -> R), [ /\ 0 < C, aer_mean_cutoff 0 1 f df &
    forall x, `|df x| <= C ].
Proof.
have [f [df test]] := aer_mean_cutoff_exists (ltr01 : (0:R)<1).
have sf := aer_mean_profile test.
have cd := @allard_radial_scalar_derivative_regular R f df sf.1 sf.2.
have ct : continuous (fun x : line => (`|df x| : R^o)).
  exact (continuous_function_composition cd norm_continuous).
pose I0 := [set x : line | (x : R) \in `[0,1]].
have ne : I0 !=set0 by exists 0; rewrite /I0 /mkset in_itv /= lexx ler01.
have [y [_ high]] := continuous_compact_maximum ne (@segment_compact R 0 1) ct.
pose C := 1+`|df y|.
have cp : 0 < C by apply: (lt_le_trans ltr01); rewrite lerDl normr_ge0.
exists C,f,df; split=> // x.
case: (leP 1 x)=> [hx|xh].
- by rewrite (aer_mean_outer test hx).2 normr0 (ltW cp).
case: (leP x 0)=> [hx|xl].
- have max0 : exists r : R, 0 < r /\ forall h : R, `|h| < r -> f (x+h) <= f x.
    exists 1; split=> // h _; rewrite (aer_mean_inner test hx).
    exact (andP (aer_mean_range test _)).2.
  have zero := norm_differential_local_maximum_zero GA (sf.2 x) max0 1.
  change (1 * df x = 0) in zero.
  by rewrite mul1r in zero; rewrite zero normr0 (ltW cp).
have ix : I0 x by rewrite /I0 /mkset in_itv /= (ltW xl) (ltW xh).
by apply: (le_trans (high x ix)); rewrite /C lerDr ler01.
Qed.
(** Source for [aer_smooth_halfline]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The bound is uniform over
    the positions and the widths of the transition. *)
Definition aer_smooth_halfline (C : R) :=
  forall a w : R, 0 < w -> exists f df,
    [ /\ aer_halfline f a w, allard_slice_smooth f df &
      forall x, `|df x| <= C/w ].

(** Source for [aer_smooth_halfline_exists]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Translate and dilate one
    fixed transition on the unit interval. *)
Theorem aer_smooth_halfline_exists : exists C : R, 0 < C /\ aer_smooth_halfline C.
Proof.
have [C [f [df [cp cut bound]]]] := aer_unit_transition.
exists C; split=> // a w wp.
pose h x := w^-1*x + -(w^-1*a).
have eq x : h x = (x-a)/w by rewrite /h -mulrBr mulrC.
have sf := allard_slice_smooth_comp (allard_slice_smooth_affine w^-1 (-(w^-1*a)))
  (aer_mean_profile cut).
exists (fun x => f (h x)), (fun x => df (h x) * w^-1); split=> //.
- split; first by move=> x; exact (aer_mean_range cut _).
  + move=> x xa; apply: (aer_mean_inner cut).
    by rewrite eq ler_pdivrMr // mul0r subr_le0.
  move=> x ax; have hx : 1 <= h x by rewrite eq ler_pdivlMr // mul1r; lra.
  exact (aer_mean_outer cut hx).1.
have ip : 0 <= w^-1 by rewrite invr_ge0 (ltW wp).
move=> x; rewrite normrM (ger0_norm ip).
exact (ler_wpM2r ip (bound _)).
Qed.
End SmoothHalfline.
