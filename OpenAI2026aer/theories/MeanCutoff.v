(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    A smooth decreasing cutoff in the squared distance. *)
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
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanCutoff.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_mean_cutoff]: blueprint lt:monotonicity,
    eq:lt:mon:cutoff. The argument of f is the squared distance
    divided by the squared radius. *)
Record aer_mean_cutoff (a b : R) (f df : R -> R) : Prop := {
  aer_mean_profile : allard_slice_smooth f df;
  aer_mean_inner : forall t, t <= a -> f t = 1;
  aer_mean_outer : forall t, b <= t -> f t = 0 /\ df t = 0;
  aer_mean_range : forall t, 0 <= f t <= 1;
  aer_mean_decrease : forall t, df t <= 0
}.

(** Source for [aer_decreasing_derivative]: blueprint lt:monotonicity,
    eq:lt:mon:cutoff. Compare the derivative with the right quotients. *)
Lemma aer_decreasing_derivative (f : R -> R) x v :
  D f x v -> (forall t, x <= t -> f t <= f x) -> v <= 0.
Proof.
move=> diff dec; rewrite leNgt; apply/negP=> v0.
have [r [r0 close]] := diff v v0.
have h0 : 0 < r/2 by rewrite divr_gt0.
have sr : 0 < `|r/2| < r by rewrite ger0_norm; lra.
have low := close _ sr; rewrite ltr_norml in low.
have pos : 0 < (f (x+r/2)-f x) / (r/2) by have := (andP low).1; lra.
by move: pos; rewrite ltr_pdivlMr // mul0r subr_gt0 ltNge dec // lerDl ltW.
Qed.

(** Source for [aer_scalar_coefficient]: blueprint lt:monotonicity,
    eq:lt:mon:cutoff. A smooth scalar function admits an actual
    differential on the whole line. *)
Lemma aer_scalar_coefficient (f : R -> R) :
  norm_class_all_orders GA GA setT f ->
  exists df, allard_slice_smooth f df.
Proof.
move=> smooth.
have [F field] := (@norm_class_firstP R R^o R^o abs abs GA GA setT f).1 (smooth 1%N).
exists (fun t => F t 1); split=> // t.
have same : coef (F t 1) = F t.
  apply: hom_ext=> v.
  change (v * F t 1 = F t v).
  rewrite -[v in RHS]mulr1.
  exact: esym (linZ (hom_linear (F t)) v 1).
rewrite same; exact (norm_class_one_differential field I).
Qed.
(** Source for [aer_mean_cutoff_exists]: blueprint lt:monotonicity,
    eq:lt:mon:cutoff. Apply the cutoff of Federer (1969),
    3.1.11, p. 223, to an affine function. *)
Theorem aer_mean_cutoff_exists (a b : R) :
  a < b -> exists f df, aer_mean_cutoff a b f df.
Proof.
move=> ab.
pose g := @ScalarUnitCutoff.value R.
have laws := @ScalarUnitCutoff.laws R.
have smooth : norm_class_all_orders GA GA setT g.
  exact: (@scalar_unit_cutoff_class_infinity R
    (fun j => @ContinuousMultilinear.space R j R^o R^o abs abs GA GA)
    (fun j => @ContinuousMultilinear.evaluation R j R^o R^o abs abs GA GA)
    (fun j => @ContinuousMultilinear.norm R j R^o R^o abs abs GA GA)
    (fun j => @ContinuousMultilinear.laws R j R^o R^o abs abs GA GA)).
have [dg sg] := aer_scalar_coefficient smooth.
pose c := (b-a)^-1.
pose h (t : R^o) : R^o := c*t+ -(c*a).
pose f t := g (h t).
have sf := allard_slice_smooth_comp (allard_slice_smooth_affine c (- (c*a))) sg.
have [df ds] := @aer_scalar_coefficient f sf.1.
have c0 : 0 < c by rewrite /c invr_gt0 subr_gt0.
have outer t : b <= t -> f t = 0.
  move=> high; apply: (@scalar_unit_cutoff_upper R g laws).
  by rewrite /h -mulrBr /c mulrC ler_pdivlMr ?subr_gt0 // mul1r lerD2r.
have dec t : df t <= 0.
  have dt := real_curve_derivative_from_differential (ds.2 t).
  apply: (aer_decreasing_derivative dt)=> u tu.
  apply: (@scalar_unit_cutoff_nonincreasing R g laws).
  by rewrite /h lerD2r ler_pM2l.
exists f,df; constructor=> //.
- move=> t low; apply: (@scalar_unit_cutoff_lower R g laws).
  by rewrite /h subr_le0 ler_pM2l.
- move=> t high; have zero := outer t high; split=> //.
  have nd := has_real_curve_derivative_subtract
    (real_curve_derivative_from_differential ((@allard_slice_smooth_const R 0).2 t))
    (real_curve_derivative_from_differential (ds.2 t)).
  have ge : 0-df t <= 0.
    apply: (aer_decreasing_derivative nd)=> u tu; by rewrite (outer _ (le_trans high tu)) zero.
  have := dec t; lra.
by move=> t; exact: scalar_unit_cutoff_bounds laws (h t).
Qed.
End MeanCutoff.
