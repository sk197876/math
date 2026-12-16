(** MK2, Lemma 6.16, pp. 21–22.
    A bounded Hessian controls the derivative of each evaluation
    of the first differential along a line. Absolute continuity
    gives the stated integral of the actual Hessian slot. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP RealMetricBackground
  SymmetricForms SymmetricOperatorNorm SymmetricFormWords SymmetricFormListSlots
  EllipticSystemForms NormDifferentialUP NormDifferentialAffineLine NormDifferentialConvexBound
  NormDifferentialScalar NormedCurveDerivativeUP NormHigherCurveDerivativeUP
  RealAbsoluteContinuityUP LipschitzRealAbsoluteContinuity RealCurveDerivativeUP RealCurveDerivativeIntegrands
  RealDerivativeRepresentative LebesgueScalarMeasure MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedHessianSegment.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B := (S_m H R^o 2).
Local Notation T := (real_line_metric R).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation coefficient := (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o).

Theorem mk2_6_16_bounded_hessian_segment (dF : H -> Hom H R^o)
    (Hess : H -> B) (s t w : H) (L : H -> Hom H R^o) (M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) ->
  (forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun a =>
      elliptic_form_value (Hess (s + a *: (t - s))) (t - s) w))
    (dF t w - dF s w)%:E.
Proof.
move=> hM0 hM hD hL.
pose v := t-s.
pose f a := dF (s+a*:v) w.
pose g a := elliptic_form_value (Hess (s+a*:v)) v w.
have hDiff a : has_norm_differential NS NS setT f a (coefficient (g a)).
  have hd := @norm_differential_along_affine_line R H R^o N NS
    hN GS setT (fun z => dF z w) s v a (L (s+a*:v)) (hD (s+a*:v)).
  have e : hom_comp (L (s+a*:v)) (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R H v) = coefficient (g a).
    apply: hom_ext=> b; rewrite hom_compE.
    change (L (s+a*:v) (b*:v) = b * g a).
    rewrite linearZ.
    change (b * L (s+a*:v) v = b * g a).
    by rewrite hL.
  by rewrite -e.
have hgBound a : `|g a| <= M*N v*N w.
  have h := @symmetric_form_word_norm_bound R H R^o N NS hN GS.1 2
    (Hess (s+a*:v)) M (hM (s+a*:v)) [:: v; w] erefl.
  rewrite !big_cons big_nil mulr1 mulrA in h.
  have e : sform_words (Hess (s+a*:v)) [:: v; w] = g a.
    exact: (@sform_wordsE R H R^o 2 (Hess (s+a*:v)) [tuple v; w]).
  by rewrite e in h.
pose C := M*N v*N w.
have hC : 0 <= C by rewrite /C !mulr_ge0 ?inner_norm_nonnegative.
have hlip x y : `|f x-f y| <= C*`|x-y|.
  apply: (@norm_differential_convex_bound R R^o R^o NS NS GS GS setT setT f C
    (fun _ _ _ _ _ _ _ => Logic.I) hC _ x y Logic.I Logic.I).
  move=> a _; exists (coefficient (g a)); split; first exact: hDiff.
  move=> b; change (`|b*g a| <= C*`|b|).
  rewrite normrM mulrC; exact: (ler_wpM2r (normr_ge0 b) (hgBound a)).
have hFTC := @lipschitz_real_derivative_integral_increment R f C 0 1 hC hlip ltr01.
have hI := hFTC 1 ler01 (lexx _).
have hgReal a : has_real_curve_derivative f a (g a).
  apply: (scalar_normed_curve_derivative f a (g a)).1.
  have h := (@norm_differential_real_source R R^o NS GS setT f a
    (coefficient (g a))).1 (hDiff a).
  have hDer := h.2.
  change (has_normed_curve_derivative NS f a (1*g a)) in hDer.
  by rewrite mul1r in hDer.
have ef : f 1-f 0 = dF t w-dF s w.
  have e : s + (t-s) = t by rewrite addrC subrK.
  by rewrite /f scale1r scale0r addr0 /v e.
rewrite ef in hI.
apply: (measure_integral_graph_equivalent _ hI)=> a z.
rewrite !partial_function_zero_extension_graph.
have eg : partial_function_graph (real_curve_derivative_integrand f) a z <->
    partial_function_graph (real_total_integrand g) a z.
  rewrite real_curve_derivative_integrand_graph real_total_integrand_graph.
  split.
  - move=> [b [hb <-]]; congr _%:E.
    exact: (etrans (esym (real_derivative_representative_value (hgReal a)))
      (real_derivative_representative_value hb)).
  by move=> hz; exists (g a); split=> //; exact: hgReal.
by rewrite eg.
Qed.
End BoundedHessianSegment.
