(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The positive part to an integral power, including its
    derivative at zero. *)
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
From OpenAI2026aer Require Import RadialKernel RadialWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositivePower.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation u p x := ((Num.max 0 x)^+p).

(** Source for [aer_positive_power_derivative]: blueprint in:frequency,
    eq:in:normalflux and eq:in:heightidentity. The derivative at
    the boundary of the support is zero. *)
Lemma aer_positive_power_derivative (k : nat) (x : R) :
  D (fun y => u k.+2 y) x (k.+2%:R * u k.+1 x).
Proof.
case: (leP x 0)=> [nonpos|pos]; last first.
- move=> e e0.
  have [d [d0 inc]] := real_curve_power_actual_derivative x k.+2 e0.
  exists (Num.min d x); split; first by rewrite lt_min d0.
  move=> h /andP[nz]; rewrite lt_min=> /andP[small bound].
  have xh : 0 <= x+h by move: bound; rewrite ltr_norml=> /andP[lo _]; lra.
  by rewrite (max_r xh) (max_r (ltW pos)); exact: inc h (introT andP (conj nz small)).
case: (leP 0 x)=> [zero|neg]; last first.
- move=> e e0; exists (-x); split; first by rewrite oppr_gt0.
  move=> h /andP[nz]; rewrite ltr_norml=> /andP[_ high].
  have xh : x+h <= 0 by lra.
  by rewrite (max_l xh) (max_l nonpos) !expr0n /= subrr mul0r mulr0 subrr normr0.
have x0 : x = 0 by apply/eqP; rewrite eq_le nonpos zero.
rewrite x0 ?maxxx expr0n /= mulr0.
move=> e e0; exists (Num.min 1 e); split; first by rewrite lt_min ltr01.
move=> h /andP[nz]; rewrite lt_min=> /andP[small bound].
rewrite add0r ?maxxx expr0n /= !subr0.
case: (leP 0 h)=> sign; last by rewrite expr0n /= mul0r normr0.
have ne : h != 0 by rewrite -normr_gt0.
rewrite exprSr mulfK // normrX exprS.
have le := exprn_ile1 k (normr_ge0 h) (ltW small).
apply: (le_lt_trans _ bound).
by rewrite -[leRHS]mulr1 ler_wpM2l ?normr_ge0.
Qed.
(** Source for [aer_scalar_test_field]: blueprint in:frequency.
    The second derivative need only exist to ensure the continuity
    of the first derivative. *)
Lemma aer_scalar_test_field (f df : R -> R) :
  (forall x, D f x (df x)) -> (forall x, exists d, D df x d) ->
  is_norm_class_one_field abs abs setT f (fun x => coef (df x)).
Proof.
move=> diff twice.
have actual x := real_curve_derivative_full_differential (diff x).
split.
- move=> x _; split; first by exists 1; split=> //; exact: ltr01.
  move=> e e0; exact (norm_differential_continuous_at GA (actual x) e0).
- by move=> x _; exact (actual x).
move=> x _ e e0.
have [v dv] := twice x.
have [d [d0 inc]] := norm_differential_continuous_at GA
  (real_curve_derivative_full_differential dv) e0.
exists d; split=> // h _ small y.
rewrite (linB (hom_eval_linear _)).
change (`|y*df (x+h) - y*df x| <= e * `|y|).
rewrite -mulrBr normrM mulrC ler_wpM2r ?normr_ge0 //.
exact (ltW (inc h I small)).
Qed.

(** Source for [aer_positive_power_field]: blueprint in:frequency,
    eq:in:normalflux and eq:in:heightidentity. *)
Theorem aer_positive_power_field (p : nat) :
  (3 <= p)%N ->
  is_norm_class_one_field abs abs setT (fun y => u p y)
    (fun x => coef (p%:R * u p.-1 x)).
Proof.
case: p=> [|[|[|k]]] // _.
apply: aer_scalar_test_field; first by move=> x; exact: aer_positive_power_derivative.
move=> x; eexists.
exact: (real_curve_derivative_scale _ (aer_positive_power_derivative k x)).
Qed.
End PositivePower.
