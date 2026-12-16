(** Menne (2012), Lemma 7.8, p. 42.
    Extend the adjoint equation to the original zero-trace field by
    approximating that field and its weak gradient in L1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric SymmetricForms CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAbsolute MeasureIntegralComparison PartialFunctionUP
  PartialAbsolutePartsGraph PartialExtendedOrderLoci SummableRealFunctionUP
  SummableRealArithmetic RestrictedIntegralIdentity Bilinear EllipticSystemForms.
From Menne2012 Require Import ConstantCoefficientSystem.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegralError.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma menne_adjoint_integral_error_bound (f g h : X -> R) (a b d C : R) :
  Int f a -> Int g b -> Int h d ->
  measure_almost_everywhere mu [set x | `|f x-g x| <= C*h x] ->
  `|a-b| <= C*d.
Proof.
move=> hf hg hh hA.
have hDiff := @real_total_integral_subtract R X mu hm f g a b hf hg.
have [v [hv hV]] := @measure_integral_absolute_bound R X mu hm _ _ hDiff.
have hMaj := @real_total_integral_scale R X mu hm h d C hh.
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (fun x => f x-g x)))
      (real_total_integrand (fun x => C*h x))).
  apply: (measure_almost_everywhere_mono hm _ hA)=> x hx.
  exists (`|f x-g x|)%:E,(C*h x)%:E; split.
  - exists (f x-g x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin.
have hOrd := le_trans hV (@measure_integral_monotone R X mu hm _ _ _ _ hv hMaj hDom).
by move: hOrd; rewrite abse_EFin lee_fin.
Qed.
End IntegralError.

Section ReverseEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation J := (@euclidean_inner_product R k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Hypothesis hU : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation D := (@current_map_differential R m k U).

Theorem menne_7_8_reverse_adjoint_test_limit
    (Q : A) (c K M B b v : R) (theta u : X -> Y) (Du Deta : X -> H) :
  0 <= M -> 0 <= B ->
  menne_7_1_elliptic_coefficients c K Q ->
  measure_almost_everywhere mu [set x | NY (theta x) <= B] ->
  measure_almost_everywhere mu [set x | NH (Deta x) <= M] ->
  Int (fun x => J (theta x) (u x)) b ->
  is_elliptic_energy U (fun _ => Q) Deta Du v ->
  (forall zeta, is_elliptic_system_test U zeta -> exists q : R,
    Int (fun x => J (theta x) (zeta x)) q /\
    is_elliptic_energy U (fun _ => Q) Deta (D zeta) (-q)) ->
  (forall e : R, 0 < e -> exists (zeta : X -> Y) (e0 e1 : R),
    is_elliptic_system_test U zeta /\
    Int (fun x => NY (zeta x-u x)) e0 /\
    Int (fun x => NH (D zeta x-Du x)) e1 /\
    e0 < e /\ e1 < e) ->
  v = -b.
Proof.
move=> hM hB hQ hTheta hEta hRhs hEnergy hWeak hApprox.
have [_ _ hcK _ [hc _]] := hQ.
have hK0 := ltW (lt_le_trans hc hcK).
have hKM := mulr_ge0 hK0 hM.
pose L := B+K*M+1.
have hL : 0 < L by rewrite /L; lra.
have hv0 : `|v+b| <= 0.
  apply/ler_addgt0Pr=> delta hdelta.
  have he : 0 < delta/L by rewrite divr_gt0.
  have [zeta [e0 [e1 [hTest [hI0 [hI1 [hSmall0 hSmall1]]]]]]] := hApprox (delta/L) he.
  have [q [hq hZ]] := hWeak zeta hTest.
  have hR : `|q-b| <= B*e0.
    apply: (@menne_adjoint_integral_error_bound R X mu hm
      (fun x => J (theta x) (zeta x)) (fun x => J (theta x) (u x))
      (fun x => NY (zeta x-u x)) q b e0 B hq hRhs hI0).
    apply: (measure_almost_everywhere_mono hm _ hTheta)=> x hx.
    change (`|J (theta x) (zeta x)-J (theta x) (u x)| <= B*NY (zeta x-u x)).
    rewrite -(bilBr (inner_bilinear hY)).
    apply: le_trans (inner_cauchy hY _ _) _.
    exact: (@ler_wpM2r R _ (inner_norm_nonnegative hY _) _ _ hx).
  have hZ' := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2 hZ.
  have hEnergy' := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2 hEnergy.
  have hV : `|-q-v| <= (K*M)*e1.
    apply: (@menne_adjoint_integral_error_bound R X mu hm
      (fun x => elliptic_form_value Q (Deta x) (D zeta x))
      (fun x => elliptic_form_value Q (Deta x) (Du x))
      (fun x => NH (D zeta x-Du x)) (-q) v e1 (K*M) hZ' hEnergy' hI1).
    apply: (measure_almost_everywhere_mono hm _ hEta)=> x hx.
    change (`|elliptic_form_value Q (Deta x) (D zeta x)-
      elliptic_form_value Q (Deta x) (Du x)| <= (K*M)*NH (D zeta x-Du x)).
    rewrite -(bilBr (elliptic_form_symmetric_bilinear Q).1).
    apply: le_trans (menne_7_1_bilinear_bound hQ _ _) _.
    apply: (@ler_wpM2r R _ (inner_norm_nonnegative hH _)).
    exact: (@ler_wpM2l R K hK0 _ _ hx).
  have hId : v+b = -(-q-v)-(q-b) by lra.
  have hTri := ler_normD (-(-q-v)) (-(q-b)).
  rewrite -hId !normrN in hTri.
  have hTotal := le_trans hTri (lerD hV hR).
  apply: le_trans hTotal _.
  have hL0 := @ler_wpM2l R B hB _ _ (ltW hSmall0).
  have hL1 := @ler_wpM2l R (K*M) hKM _ _ (ltW hSmall1).
  have hStrict : (B+K*M)*(delta/L) < delta.
    rewrite mulrA ltr_pdivrMr // /L mulrDr mulr1.
    lra.
  rewrite add0r; apply: le_trans (lerD hL1 hL0) _.
  rewrite -mulrDl addrC.
  exact: ltW hStrict.
apply/eqP; by rewrite -subr_eq0 opprK -normr_eq0 eq_le hv0 normr_ge0.
Qed.
End ReverseEnergy.
