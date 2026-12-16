(** MK2, Lemma 6.11. Pass the signed weak equation to the
    bounded-gradient adjoint approximants. This is the mixed
    energy argument of Menne (2012), Lemma 7.8, with the
    almost-everywhere bound for the variable coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric EuclideanLebesgueDimensions
  SymmetricForms CurrentMapDifferential EllipticSystemForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic RestrictedIntegralIdentity PartialAbsolutePartsGraph
  PartialExtendedOrderLoci PartialDominatedConvergence MeasureBoundedConvergence
  MeasureIntegralUniqueness ExtendedRealOrderLimit ExtendedRealLimitBounds
  ExtendedRealOrderTopology RealDifferenceOrderLimit RealScalarOrderLimits
  ExtendedDominatedLimit.
From Federer Require Import SymmetricOperatorNorm HilbertFormCompactness RealNormUP Bilinear InnerProductUP
  InnerNormInequalities.
From Menne2012 Require Import AdjointReverseEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointVariableTestLimit.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation A := (S_m H R^o 2).

Theorem mk2_6_11_variable_adjoint_test_limit (U : set T) (a : X -> A) (M : R)
    (Du Deta : X -> H) (F : (X -> Y) -> R) (eta : nat -> X -> Y)
    (d B C b : R) (btest : nat -> R) :
  measure_measurable Leb U -> 0 <= M ->
  measure_almost_everywhere (measure_restrict Leb U) [set x | (op (a x) <= M%:E)%E] ->
  (forall phi, is_elliptic_system_test U phi ->
    is_elliptic_energy U a (@current_map_differential R m k U phi) Du (-F phi)) ->
  (forall i, is_elliptic_system_test U (eta i)) ->
  let mu := measure_restrict Leb U in
  let D i := @current_map_differential R m k U (eta i) in
  is_measure_integral mu (real_total_integrand (fun x => NH (Du x))) d%:E ->
  (forall i, 0 <= btest i <= B) ->
  (forall i, measure_almost_everywhere mu [set x | NH (D i x) <= btest i]) ->
  (forall i, `|F (eta i)| <= C * btest i) ->
  extended_order_limit (fun i => (btest i)%:E) b%:E ->
  is_measure_measurable_function mu (real_total_integrand
    (fun x => elliptic_form_value (a x) (Deta x) (Du x))) ->
  measure_almost_everywhere mu [set x | extended_order_limit
    (fun i => (elliptic_form_value (a x) (D i x) (Du x))%:E)
    (elliptic_form_value (a x) (Deta x) (Du x))%:E] ->
  exists v : R, is_elliptic_energy U a Deta Du v /\ `|v| <= C*b.
Proof.
move=> hU hM hA hEq hTests mu D hd hB hGrad hT hb hMeas hConv.
have hm := measure_restrict_is_measure hLeb U.
pose f i x := elliptic_form_value (a x) (D i x) (Du x).
pose g x := elliptic_form_value (a x) (Deta x) (Du x).
pose H0 x := (M*B)*NH (Du x).
have hDomSum : is_measure_summable mu (real_total_integrand H0).
  exists ((M*B)*d).
  exact: (@real_total_integral_scale R T mu hm (fun x => NH (Du x)) d (M*B) hd).
have hInt i : is_measure_integral mu (real_total_integrand (f i)) (-F (eta i))%:E.
  apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2.
  exact: (hEq (eta i) (hTests i)).
have hDom i : measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (f i)))
      (real_total_integrand H0)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (@measure_almost_everywhere_and R T mu hm _ _ (hGrad i) hA))=> x [hx hAx].
  exists (`|f i x|)%:E,(H0 x)%:E; split.
  - exists (f i x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first exact/real_total_integrand_graph.
    rewrite lee_fin /H0; apply: le_trans (@elliptic_form_value_bound R H NH GH (a x) M hAx _ _) _.
    have hmB : M * NH (D i x) <= M * B :=
      @ler_wpM2l R M hM _ _ (le_trans hx (andP (hB i)).2).
    have hmul := @ler_wpM2r R (NH (Du x)) (inner_norm_nonnegative hH _) _ _ hmB.
    exact: hmul.
have hLim : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun i => real_total_integrand (f i)) (real_total_integrand g)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hConv)=> x hx.
  exists (fun i => (f i x)%:E),(g x)%:E; split.
  - move=> i; exact/real_total_integrand_graph.
  - split; first exact/real_total_integrand_graph.
    exact: hx.
have [values [errors [v [hValues [hV [_ [_ hVL]]]]]]] :=
  @measure_bounded_convergence R T mu hm
    (fun i => real_total_integrand (f i)) (real_total_integrand g)
    (real_total_integrand H0) hDomSum (fun i => (hInt i).1) hMeas hDom hLim.
have eValues i : values i = -F (eta i) :=
  EFin_inj (measure_integral_unique (hValues i) (hInt i)).
exists v; split.
- exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).1 hV).
- have hPass (w : nat -> R) z :
      extended_order_limit (fun i => (w i)%:E) z%:E ->
      (forall i, w i <= C*btest i) -> z <= C*b.
    move=> hw hLe.
    have h := real_difference_order_limit hw (real_scalar_order_limit C hb).
    have hBound i : ((w i-C*btest i)%:E <= 0)%E.
      by rewrite lee_fin subr_le0.
    by move: (@extended_order_limit_upper_bound R _ _ 0 h hBound); rewrite lee_fin subr_le0.
  have hAbs i : `|values i| <= C*btest i by rewrite eValues normrN.
  rewrite ler_norml; apply/andP; split.
  + rewrite lerNl.
    have hNeg := real_scalar_order_limit (-1) hVL.
    rewrite mulN1r in hNeg.
    apply: (hPass (fun i => -values i) _ _ _).
    * have e : (fun i => (-1 * values i)%:E) = (fun i => (-values i)%:E).
        by apply: funext=> i; rewrite mulN1r.
      by rewrite -e.
    * move=> i; apply: le_trans _ (hAbs i).
      by rewrite -[X in _ <= X]normrN; exact: ler_norm.
  + apply: hPass hVL _ => i.
    exact: le_trans (ler_norm _) (hAbs i).
Qed.

End AdjointVariableTestLimit.

Section AdjointVariableReverseTestLimit.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Hypothesis hU : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation D := (@current_map_differential R m k U).

Theorem mk2_6_11_variable_reverse_adjoint_test_limit
    (Q : X -> A) (K M B b v : R) (theta u : X -> Y) (Du Deta : X -> H) :
  0 <= M -> 0 <= B ->
  0 <= K -> measure_almost_everywhere mu [set x | (op (Q x) <= K%:E)%E] ->
  measure_almost_everywhere mu [set x | NY (theta x) <= B] ->
  measure_almost_everywhere mu [set x | NH (Deta x) <= M] ->
  Int (fun x => J (theta x) (u x)) b ->
  is_elliptic_energy U Q Deta Du v ->
  (forall zeta, is_elliptic_system_test U zeta -> exists q : R,
    Int (fun x => J (theta x) (zeta x)) q /\
    is_elliptic_energy U Q Deta (D zeta) (-q)) ->
  (forall e : R, 0 < e -> exists (zeta : X -> Y) (e0 e1 : R),
    is_elliptic_system_test U zeta /\
    Int (fun x => NY (zeta x-u x)) e0 /\
    Int (fun x => NH (D zeta x-Du x)) e1 /\
    e0 < e /\ e1 < e) ->
  v = -b.
Proof.
move=> hM hB hK0 hQ hTheta hEta hRhs hEnergy hWeak hApprox.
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
      (fun x => elliptic_form_value (Q x) (Deta x) (D zeta x))
      (fun x => elliptic_form_value (Q x) (Deta x) (Du x))
      (fun x => NH (D zeta x-Du x)) (-q) v e1 (K*M) hZ' hEnergy' hI1).
    apply: (measure_almost_everywhere_mono hm _ (@measure_almost_everywhere_and R T mu hm _ _ hEta hQ))=> x [hx hQx].
    change (`|elliptic_form_value (Q x) (Deta x) (D zeta x)-
      elliptic_form_value (Q x) (Deta x) (Du x)| <= (K*M)*NH (D zeta x-Du x)).
    rewrite -(bilBr (elliptic_form_symmetric_bilinear (Q x)).1).
    apply: le_trans (@elliptic_form_value_bound R H NH GH (Q x) K hQx _ _) _.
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
End AdjointVariableReverseTestLimit.
