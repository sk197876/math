(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). After changing the order of integration, the lower
    endpoint of the segment parameter gives the power of the
    distance in the order-one potential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP LocalUniquenessExample NormDifferentialUP
  NormDifferentialLocal NormClassOneLaws NormClassOneUP NormHigherCurveDerivativeUP
  RealCurveDerivativeUP RealCurvePolynomialDerivatives RealCurveDerivativeAlgebra
  LebesgueScalarMeasure MeasureSubsetIntegral SummableRealFunctionUP.
From GT2001 Require Import PotentialMeanRay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanTimeWeight.
Variable R : realType.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation pos := [set t : R | 0 < t].

Local Lemma gt_inverse_nat_power_derivative (n : nat) (x : R) :
  (0 < n)%N -> 0 < x ->
  has_real_curve_derivative (fun t => (t^+n)^-1) x (-n%:R*(x^+n.+1)^-1).
Proof.
case: n=> [|n] // _ hx.
have hPow : 0 < x^+n.+1 by rewrite exprn_gt0.
have h := @real_curve_derivative_compose R (fun t : R => t^+n.+1) (fun t : R => t^-1)
  x (n.+1%:R*x^+n) (-(((x^+n.+1)^-1)^+2))
  (@real_curve_power_actual_derivative R x n.+1)
  (@real_curve_reciprocal_actual_derivative R (x^+n.+1) (lt0r_neq0 hPow)).
have e : n.+1%:R*x^+n*(-(((x^+n.+1)^-1)^+2)) =
    -n.+1%:R*(x^+n.+2)^-1.
  rewrite !exprS invfM.
  field; by rewrite ?gt_eqF ?exprn_gt0.
by rewrite e in h.
Qed.

Local Lemma gt_mean_time_pos_interior x : pos x -> norm_domain_interior NS pos x.
Proof.
move=> hx; exists x; split=> // h hh.
change (0 < x+h).
move: hh; rewrite ltr_norml=> /andP [hLower _].
lra.
Qed.

Theorem gt_7_16_mean_time_weight (n : nat) (a : R) :
  (0 < n)%N -> 0 < a -> a <= 1 ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,1]
    (real_total_integrand (fun t => (t^+n.+1)^-1)) ((a^+n)^-1/n%:R-1/n%:R)%:E.
Proof.
move=> hn ha hA.
pose f (t : R) := -(n%:R)^-1*(t^+n)^-1.
pose g (t : R) := (t^+n.+1)^-1.
have hn0 : (n%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
have hP x (hx : pos x) : has_norm_differential NS NS pos f x
    (@scalar_coefficient_linear_map R R^o (g x)).
  have h := @real_curve_derivative_scale R _ x _ (-(n%:R)^-1)
    (@gt_inverse_nat_power_derivative n x hn hx).
  have e : (-(n%:R)^-1)*(-n%:R*(x^+n.+1)^-1) = g x.
    have eC : (-(n%:R)^-1)*(-n%:R) = (1:R) by rewrite mulrN mulNr opprK mulVf.
    by rewrite /g mulrA eC mul1r.
  rewrite e in h.
  exact: (@norm_differential_restrict R R^o R^o NS NS setT pos f x _
    (fun _ _ => Logic.I) (gt_mean_time_pos_interior hx)
    (@real_curve_derivative_full_differential R f x (g x) h)).
have hG : norm_class_zero NS NS pos g.
  apply: (@norm_everywhere_differentiable_class_zero R R^o R^o NS NS GS pos
    g (fun x => @scalar_coefficient_linear_map R R^o (-n.+1%:R*(x^+n.+2)^-1)))=> x hx.
  have h := @gt_inverse_nat_power_derivative n.+1 x (ltn0Sn n) hx.
  exact: (@norm_differential_restrict R R^o R^o NS NS setT pos g x _
    (fun _ _ => Logic.I) (gt_mean_time_pos_interior hx) (real_curve_derivative_full_differential h)).
have hPos x : a <= x <= 1 -> pos x by move=> /andP [hx _]; exact: lt_le_trans ha hx.
have h := @gt_scalar_segment_integral_on_domain R pos f g a 1 hA hPos hP hG.
have e : f 1-f a = (a^+n)^-1/n%:R-1/n%:R.
  rewrite /f expr1n invr1 mulr1; ring.
by rewrite e in h.
Qed.
End MeanTimeWeight.
