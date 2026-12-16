(** Zygmund (1959), volume I, Chapter I, (9.16).
    Differentiate the boundary product x^(s-r+1) F(x)^r,
    including at a zero of the nonnegative primitive. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import Hom NormHigherCurveDerivativeUP RealPower RealPowerDifferential RealPowerSuccessor RealPowerContinuity
  RealCurveDerivativeUP RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives LocalRealDerivativeAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section WeightedHardyBoundaryDerivative.
Variable R : realType.

Lemma zygmund_I_9_16_positive_base_power_derivative (p x : R) :
  0 < x -> has_real_curve_derivative (fun y => real_power y p) x (p*real_power x (p-1)).
Proof.
move=> x0.
have linear : real_power_linear_term p x = @scalar_coefficient_linear_map R R^o (p*real_power x (p-1)).
  apply: hom_ext=> h.
  by change ((p*real_power x (p-1))*h=h*(p*real_power x (p-1))); rewrite mulrC.
have actual := @real_power_differential R p x x0.
rewrite linear in actual.
exact: real_curve_derivative_from_differential actual.
Qed.

Lemma zygmund_I_9_16_nonnegative_power_derivative (r x : R) :
  1 < r -> 0 <= x ->
  has_real_curve_derivative (fun y => real_power (Num.max 0 y) r) x (r*real_power x (r-1)).
Proof.
move=> r1 x0.
have r0 := lt_trans ltr01 r1.
have r1_pos : 0 < r-1 by rewrite subr_gt0.
case: (ltP 0 x)=> positive.
- apply: (@real_derivative_neighbourhood_agreement R (fun y => real_power y r) _ x (x/2)).
  + by rewrite divr_gt0 ?ltr0n.
  + move=> y near; have lower := ler_norm (x-y).
    rewrite distrC in lower.
    have comparison := le_lt_trans lower near.
    have y0 : 0 <= y by lra.
    by rewrite (max_idPr y0).
  exact: zygmund_I_9_16_positive_base_power_derivative.
have zero : x=0 by apply/eqP; rewrite eq_le positive x0.
rewrite zero real_power_zero_base ?gt_eqF // mulr0.
move=> eps eps0.
have [d d0 local] := @real_power_local_bound R 0 (r-1) eps (lexx 0) r1_pos eps0.
exists d; split=> // h /andP[h0 small].
pose m := Num.max 0 h.
have m0 : 0 <= m by rewrite /m le_max lexx.
have smaller : m <= `|h| by rewrite /m ge_max normr_ge0 ler_norm.
have mh : `|0-m| < d by rewrite sub0r normrN (ger0_norm m0); exact: le_lt_trans smaller small.
have close := local m m0 mh.
rewrite real_power_zero_base ?gt_eqF // sub0r normrN (ger0_norm (real_power_nonnegative _ _)) in close.
have power_eq : real_power m r=real_power m (r-1) * m.
  have exponent : r-1+1=r by rewrite subrK.
  by rewrite -{1}exponent (@real_power_positive_successor R m (r-1) m0 r1_pos).
change (`|((real_power (Num.max 0 (0+h)) r-real_power (Num.max 0 0) r)/h)-0| < eps).
rewrite add0r -/m.
rewrite maxxx real_power_zero_base ?gt_eqF // !subr0 normrM normfV (ger0_norm (real_power_nonnegative _ _)) power_eq.
apply: le_lt_trans _ close.
have ratio : m/`|h| <= 1 by rewrite ler_pdivrMr // mul1r.
have bound := @ler_wpM2l R (real_power m (r-1)) (real_power_nonnegative m (r-1)) _ _ ratio.
by rewrite -mulrA; rewrite mulr1 in bound.
Qed.

Theorem zygmund_I_9_16_boundary_product_derivative (r s : R) (F : R -> R) (x v : R) :
  1 < r -> 0 < x -> 0 <= F x -> has_real_curve_derivative F x v ->
  has_real_curve_derivative (fun t => real_power t (s-r+1)*real_power (Num.max 0 (F t)) r) x
    ((s-r+1)*real_power x (s-r)*real_power (F x) r +
      r*real_power x (s-r+1)*real_power (F x) (r-1)*v).
Proof.
move=> r1 x0 F0 actual.
have weight := @zygmund_I_9_16_positive_base_power_derivative (s-r+1) x x0.
have inner := @zygmund_I_9_16_nonnegative_power_derivative r (F x) r1 F0.
have outer := real_curve_derivative_product weight (real_curve_derivative_compose actual inner).
rewrite addrK (max_idPr F0) in outer.
have algebra : (s-r+1)*real_power x (s-r)*real_power (F x) r+
    real_power x (s-r+1)*(v*(r*real_power (F x) (r-1)))=
    (s-r+1)*real_power x (s-r)*real_power (F x) r+
    r*real_power x (s-r+1)*real_power (F x) (r-1)*v by ring.
by rewrite algebra in outer.
Qed.

End WeightedHardyBoundaryDerivative.
