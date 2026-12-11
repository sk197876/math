(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    On a compact positive interval the primitive of k t^(-k-1)
    is -t^(-k). The endpoint formula supplies the increasing
    integrator for the Stieltjes integration by parts. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  PositiveReciprocalDifferenceBound MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral SummableRealFunctionUP LebesgueScalarMeasure.
From Allard Require Import AllardRadialFactorPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalPowerPrimitive.
Variables (R : realType) (k : nat) (a b : R).
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation P t := ((t^+k)^-1).
Local Notation F t := (- P t).
Local Notation derivative t := (k%:R * (t^+k.+1)^-1).

Local Lemma power_lipschitz (x y : R) : 0 <= x <= b -> 0 <= y <= b ->
  `|x^+k-y^+k| <= k%:R * (b^+k.-1) * `|x-y|.
Proof.
move=> /andP [x0 xb] /andP [y0 yb].
have b0 := le_trans x0 xb.
elim: k=> [|[|m] IH].
- by rewrite !expr0 subrr normr0 mul0r mul0r.
- by rewrite !expr1 expr0 !mul1r.
- have factored : x^+m.+2-y^+m.+2 = x*(x^+m.+1-y^+m.+1)+(x-y)*y^+m.+1.
    by rewrite [x^+m.+2]exprSr [y^+m.+2]exprSr; ring.
  have norm_bound := ler_normD (x*(x^+m.+1-y^+m.+1)) ((x-y)*y^+m.+1).
  rewrite -factored !normrM (ger0_norm x0) (ger0_norm (exprn_ge0 _ y0)) in norm_bound.
  have first := ler_pM x0 (normr_ge0 (x^+m.+1-y^+m.+1)) xb IH.
  have second := ler_wpM2l (normr_ge0 (x-y)) (@lerXn2r R m.+1 y b y0 (le_trans y0 yb) yb).
  apply: le_trans norm_bound (le_trans (lerD first second) _).
  have sum : b * (m.+1%:R * b^+m * `|x-y|) + `|x-y| * b^+m.+1 =
      m.+2%:R * b^+m.+1 * `|x-y|.
    by rewrite -[m.+2%:R]natr1 [b^+m.+1]exprSr; ring.
  by rewrite sum.
Qed.

Lemma allard_5_2_2_radial_power_derivative (t : R) : (0 < k)%N -> 0 < t ->
  has_real_curve_derivative (fun x => F x) t (derivative t).
Proof.
case: k=> [//|m] _ t0.
have t_nonzero := gt_eqF t0.
have power_nonzero : t^+m.+1 != 0 by rewrite gt_eqF ?exprn_gt0.
have composed := real_curve_derivative_compose (real_curve_power_actual_derivative t m.+1)
  (real_curve_reciprocal_actual_derivative power_nonzero).
have negated := real_curve_derivative_scale (-1) composed.
rewrite [fun x : R => -1 * (x^+m.+1)^-1](_ : _ = (fun x : R => -(x^+m.+1)^-1)) in negated;
  last by apply: funext=> x; rewrite mulN1r.
have equal : -1 * (m.+1%:R*t^+m * -((t^+m.+1)^-1)^+2) =
    m.+1%:R * (t^+m.+2)^-1.
  rewrite [((t^+m.+1)^-1)^+2]expr2 !exprSr.
  field; by rewrite ?mulf_neq0 ?gt_eqF ?exprn_gt0.
by rewrite equal in negated.
Qed.

Theorem allard_5_2_2_radial_power_primitive (t : R) : (0 < k)%N -> 0 < a -> a < b -> a <= t -> t <= b ->
  is_measure_subset_integral L `[a,t] (real_total_integrand (fun s => derivative s)) (P a-P t)%:E.
Proof.
move=> k0 a0 ab at' tb.
pose M := (a^+k)^-1.
pose K := M^+2*(k%:R*b^+k.-1).
have b0 : 0 < b := lt_trans a0 ab.
have K0 : 0 <= K.
  have M0 : 0 <= M by rewrite /M invr_ge0 exprn_ge0 ?ltW.
  have kR0 : 0 <= (k%:R : R) by exact: ler0n.
  have bpower0 : 0 <= b^+k.-1 by rewrite exprn_ge0 ?ltW.
  by rewrite /K; apply: mulr_ge0 (mulr_ge0 kR0 bpower0); rewrite exprn_ge0.
have lipschitz x y : (a <= x <= b) -> (a <= y <= b) -> `|F x-F y| <= K * `|x-y|.
  move=> /andP [ax xb] /andP [ay yb].
  have x0 := lt_le_trans a0 ax; have y0 := lt_le_trans a0 ay.
  have px0 := exprn_gt0 k x0; have py0 := exprn_gt0 k y0.
  have upper_x : (x^+k)^-1 <= M.
    by rewrite /M lef_pV2 ?posrE ?exprn_gt0 //; exact: (@lerXn2r R k a x (ltW a0) (ltW x0) ax).
  have upper_y : (y^+k)^-1 <= M.
    by rewrite /M lef_pV2 ?posrE ?exprn_gt0 //; exact: (@lerXn2r R k a y (ltW a0) (ltW y0) ay).
  have -> : F x-F y = -(P x-P y) by ring.
  rewrite normrN.
  apply: le_trans (@positive_reciprocal_difference_bound R (x^+k) (y^+k) M px0 py0 upper_x upper_y) _.
  rewrite /K -mulrA; apply: (ler_wpM2l (sqr_ge0 M)).
  exact: power_lipschitz (andb_true_intro (conj (ltW x0) xb)) (andb_true_intro (conj (ltW y0) yb)).
have ae : measure_almost_everywhere_on L [set s : S | a <= s <= b]
    [set s : S | has_real_curve_derivative (fun x => F x) s (derivative s)].
  apply: (measure_null_subset (@lebesgue_scalar_is_measure R) _
    (measure_empty (@lebesgue_scalar_is_measure R)))=> s [/andP [as' _] fails].
  by exfalso; apply: fails; exact: allard_5_2_2_radial_power_derivative k0 (lt_le_trans a0 as').
have integral := @allard_radial_factor_prefix_integrals R a b K (fun x => F x) (fun s => derivative s)
  ab K0 lipschitz ae t at' tb.
have equal : F t-F a = P a-P t by ring.
by rewrite equal in integral.
Qed.

End ConicalPowerPrimitive.
