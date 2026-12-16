(** MK2, Remark 6.9(a) and Lemma 6.16, pp. 17 and 21–22.
    First variation of the quadratic energy, linearisation along
    the segment of weak gradients and the last coercivity inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP NormHigherCurveDerivativeUP
  NormClassOneDirectionalField NormDifferentialAffineLine
  NormOpenDomainLaws RealClassOneSegmentIntegral LebesgueScalarMeasure MeasureSubsetIntegral
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealArithmetic
  SummableRealFunctionUP SymmetricForms EllipticSystemForms EllipticWeakTestLimits Bilinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearEnergyVariation.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hmu : is_measure mu.
Variable A : X -> S_m V R^o 2.
Variables (u v : X -> V).
Local Notation B := (fun x => elliptic_form_value (A x)).
Local Notation Integral F a := (is_measure_integral mu (real_total_integrand F) a%:E).
Local Notation NS := (fun z : R^o => `|z|).

(** Source for [mk2_6_9_linear_energy_variation]: Remark 6.9(a),
    p. 17. Along v, the derivative of half the quadratic energy
    of u at zero is the mixed energy. The hypotheses give the
    actual integrals for the two gradient fields and their
    variations. The negative of this derivative is the action
    in Definition 6.2(b). *)
Theorem mk2_6_9_linear_energy_variation (J : R -> R^o) (b d : R) :
  (forall a : R, Integral (fun x => B x (u x + a *: v x) (u x + a *: v x)) (2 * J a)) ->
  Integral (fun x => B x (u x) (v x)) b ->
  Integral (fun x => B x (v x) (v x)) d ->
  has_norm_differential NS NS setT J 0 (scalar_coefficient_linear_map (b : R^o)).
Proof.
move=> hJ hB hD.
have hU : Integral (fun x => B x (u x) (u x)) (2 * J 0).
  have e : (fun x => B x (u x + 0 *: v x) (u x + 0 *: v x)) =
      (fun x => B x (u x) (u x)).
    by apply: funext=> x; rewrite !scale0r !addr0.
  by move: (hJ 0); rewrite e.
have hQuadratic a : J a = J 0 + a * b + a ^+ 2 * d / 2.
  have hMix := real_total_integral_scale hmu (2 * a) hB.
  have hDiag := real_total_integral_scale hmu (a ^+ 2) hD.
  have hAdd := real_total_integral_add hmu (real_total_integral_add hmu hU hMix) hDiag.
  have e : (fun x => B x (u x + a *: v x) (u x + a *: v x)) =
      (fun x => B x (u x) (u x) + (2 * a) * B x (u x) (v x) + a ^+ 2 * B x (v x) (v x)).
    apply: funext=> x.
    have h := elliptic_form_symmetric_bilinear (A x).
    by rewrite (bilDl h.1) !(bilDr h.1) !(bilZl h.1) !(bilZr h.1)
      [B x (v x) (u x)]h.2 /GRing.scale /=; ring.
  rewrite -e in hAdd.
  have hValue := EFin_inj (measure_integral_unique (hJ a) hAdd).
  nra.
constructor; first exact: norm_full_domain_interior.
  exists `|b|; split; first exact: normr_ge0.
  move=> a; change (`|a*b| <= `|b| * `|a|).
  by rewrite normrM mulrC.
move=> eps he; pose t := eps / (`|d| + 1).
have hDen : 0 < `|d| + 1 by have := normr_ge0 d; lra.
have ht : 0 < t by rewrite /t divr_gt0.
exists t; split=> // a _ ha.
rewrite add0r (hQuadratic a).
change (`|J 0 + a * b + a ^+ 2 * d / 2 - J 0 - a*b| <= eps * `|a|).
have -> : J 0 + a*b + a ^+ 2 * d / 2 - J 0 - a*b = a ^+ 2 * d / 2 by ring.
have hHalf0 : (0 : R) <= 2^-1 by rewrite invr_ge0 ler0n.
rewrite !normrM ?normrX (ger0_norm hHalf0).
have ha0 := normr_ge0 a.
have hd0 := normr_ge0 d.
have hSmall : `|a| * (`|d| + 1) <= eps.
  by move: ha; rewrite /t ltr_pdivlMr //; move/ltW.
rewrite ?expr2; nra.
Qed.
End LinearEnergyVariation.

Section SegmentLinearisation.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).

(** Source for [mk2_6_16_segment_linearisation]: the averaged
    Hessian in the proof of Lemma 6.16, p. 21, obtained by applying
    the fundamental theorem of calculus on the segment from s to t. *)
Lemma mk2_6_16_segment_linearisation (dF : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (s t w : H) (L : H -> Hom H R^o) :
  is_norm_class_one_field N NS setT (fun z => dF z w) L ->
  (forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun a =>
      elliptic_form_value (Hess (s + a *: (t - s))) (t - s) w))
    (dF t w - dF s w)%:E.
Proof.
move=> hC hL.
pose v := t - s.
pose F a := dF (s + a *: v) w.
pose d a := L (s + a *: v) v.
have hAlong := @norm_class_one_directional_continuous R H R^o N NS
  GH GS setT (fun z => dF z w) L v hC.
have hContinuous := @norm_class_zero_along_affine_line R H R^o N NS
  GH setT (fun z => L z v) s v hAlong.
have hDifferential a : has_norm_differential NS NS setT F a
    (scalar_coefficient_linear_map (d a)).
  have hFull := @norm_class_one_differential R H R^o N NS
    setT (fun z => dF z w) L hC (s+a*:v) Logic.I.
  have hc := @norm_differential_along_affine_line R H R^o N NS
    GH GS setT (fun z => dF z w) s v a (L (s+a*:v)) hFull.
  have e : hom_comp (L (s + a *: v)) (scalar_coefficient_linear_map v) =
      scalar_coefficient_linear_map (d a).
    apply: hom_ext=> b; rewrite hom_compE.
    change (L (s + a *: v) (b *: v) = b *: L (s + a *: v) v).
    by rewrite linearZ.
  by rewrite -e.
have hSeg := @real_class_one_segment_integral R F d 0 1 ler01 hDifferential hContinuous.
have eF : F 1 - F 0 = dF t w - dF s w.
  have e : s + (t - s) = t by rewrite addrC subrK.
  by rewrite /F scale1r scale0r addr0 /v e.
have eD : d = (fun a => elliptic_form_value (Hess (s + a *: (t - s))) (t - s) w).
  by apply: funext=> a; rewrite /d hL.
by rewrite eF eD in hSeg.
Qed.
End SegmentLinearisation.

(** Source for [mk2_6_16_coercive_energy_bound]: the last line of
    the proof of Lemma 6.16, p. 22. Cancel one factor of the
    gradient norm after passage to the zero-trace comparison
    function. The zero gradient case is included. *)
Lemma mk2_6_16_coercive_energy_bound (R : realType) (c M d e neg : R) :
  0 < c -> 0 <= M -> 0 <= d -> 0 <= e -> 0 <= neg ->
  c * d ^+ 2 <= (M * e + neg) * d ->
  d <= c^-1 * (M * e + neg).
Proof.
move=> hc hM hd he hneg hEnergy.
case: (eqVneq d 0)=> [->|hd0].
  by rewrite mulr_ge0 ?invr_ge0 ?addr_ge0 ?mulr_ge0 // ltW.
have hdp : 0 < d by rewrite lt0r hd0 hd.
have h := hEnergy; rewrite expr2 mulrA (ler_pM2r hdp) in h.
by rewrite mulrC ler_pdivlMr // mulrC.
Qed.

(** Source for [mk2_6_16_comparison_from_test_limits]: Lemma 6.16,
    p. 22. In the tested identity, a is the mixed energy with
    the gradient of v-u, b is the mixed energy with the gradient
    of u-w, and f is the evaluation of L_F(v). The gradient norms
    of the tests converge to d. The mixed energies in a converge
    to the energy of v-u, which is at least c*d^2. *)
Lemma mk2_6_16_comparison_from_test_limits (R : realType)
    (c M d e neg energy : R) (a b f norm : nat -> R) :
  0 < c -> 0 <= M -> 0 <= d -> 0 <= e -> 0 <= neg ->
  c * d ^+ 2 <= energy ->
  (forall n, a n = - b n - f n) ->
  (forall n, `|b n| <= M * e * norm n) ->
  (forall n, `|f n| <= neg * norm n) ->
  (forall epsilon : R, 0 < epsilon ->
    exists j, forall n, (j <= n)%N -> `|a n - energy| < epsilon) ->
  (forall epsilon : R, 0 < epsilon ->
    exists j, forall n, (j <= n)%N -> `|norm n - d| < epsilon) ->
  d <= c^-1 * (M * e + neg).
Proof.
move=> hc hM hd he hneg hEnergy hEq hMixed hAction hLimit hNorm.
have hTest n : a n <= (M * e + neg) * norm n.
  rewrite hEq mulrDl; apply: lerD.
  - have h := ler_norm (- b n).
    by apply: le_trans h _; rewrite normrN; exact: hMixed.
  - have h := ler_norm (- f n).
    by apply: le_trans h _; rewrite normrN; exact: hAction.
have hZero epsilon : 0 < epsilon ->
    exists j, forall n, (j <= n)%N -> `|(0 : R) - 0| < epsilon.
  by move=> heps; exists 0%N=> n _; rewrite subrr normr0.
have hLimit' := @elliptic_finite_test_affine_limit R
  (fun _ : nat => 0) norm 0 d (M*e+neg) hZero hNorm.
have hScaled epsilon : 0 < epsilon ->
    exists j, forall n, (j <= n)%N ->
      `|(M*e+neg)*norm n - (M*e+neg)*d| < epsilon.
  move=> heps; have [j h] := hLimit' epsilon heps.
  exists j=> n hn; by move: (h n hn); rewrite !add0r.
have hFinal := elliptic_finite_test_limit_order hLimit hScaled hTest.
exact: (mk2_6_16_coercive_energy_bound hc hM hd he hneg (le_trans hEnergy hFinal)).
Qed.
