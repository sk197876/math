(** Menne (2012), Lemma 7.8, p. 42.
    Pass to the limit in the mixed energy against the adjoint
    solution, using the bounded-gradient approximating tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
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
From Menne2012 Require Import ConstantCoefficientSystem.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointTestLimit.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation A := (S_m H R^o 2).

(** Source for [menne_7_8_adjoint_test_limit]: the limiting energy
    and its bound in the proof of Lemma 7.8, p. 42. The gradients
    of the approximating tests have bounds b_i converging to b.
    Deta is the weak gradient of the adjoint solution. *)
Theorem menne_7_8_adjoint_test_limit (U : set T) (a : A) (c M : R)
    (Du Deta : X -> H) (F : (X -> Y) -> R) (eta : nat -> X -> Y)
    (d B C b : R) (btest : nat -> R) :
  measure_measurable Leb U -> menne_7_1_elliptic_coefficients c M a ->
  menne_7_1_signed_weak_equation U a Du F ->
  (forall i, is_elliptic_system_test U (eta i)) ->
  let mu := measure_restrict Leb U in
  let D i := @current_map_differential R m k U (eta i) in
  is_measure_integral mu (real_total_integrand (fun x => NH (Du x))) d%:E ->
  (forall i, 0 <= btest i <= B) ->
  (forall i, measure_almost_everywhere mu [set x | NH (D i x) <= btest i]) ->
  (forall i, `|F (eta i)| <= C * btest i) ->
  extended_order_limit (fun i => (btest i)%:E) b%:E ->
  is_measure_measurable_function mu (real_total_integrand
    (fun x => elliptic_form_value a (Deta x) (Du x))) ->
  measure_almost_everywhere mu [set x | extended_order_limit
    (fun i => (elliptic_form_value a (D i x) (Du x))%:E)
    (elliptic_form_value a (Deta x) (Du x))%:E] ->
  exists v : R, is_elliptic_energy U (fun _ => a) Deta Du v /\ `|v| <= C*b.
Proof.
move=> hU ha hEq hTests mu D hd hB hGrad hT hb hMeas hConv.
have hm := measure_restrict_is_measure hLeb U.
pose f i x := elliptic_form_value a (D i x) (Du x).
pose g x := elliptic_form_value a (Deta x) (Du x).
pose H0 x := (M*B)*NH (Du x).
have hH : is_measure_summable mu (real_total_integrand H0).
  exists ((M*B)*d).
  exact: (@real_total_integral_scale R T mu hm (fun x => NH (Du x)) d (M*B) hd).
have hInt i : is_measure_integral mu (real_total_integrand (f i)) (-F (eta i))%:E.
  apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2.
  exact: (hEq (eta i) (hTests i)).
have hDom i : measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (f i)))
      (real_total_integrand H0)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (hGrad i))=> x hx.
  exists (`|f i x|)%:E,(H0 x)%:E; split.
  - exists (f i x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first exact/real_total_integrand_graph.
    rewrite lee_fin /H0; apply: le_trans (menne_7_1_bilinear_bound ha _ _) _.
    have [_ _ hcM _ [hc _]] := ha.
    apply: (ler_wpM2r (inner_norm_nonnegative _ _)).
    exact: (ler_wpM2l (ltW (lt_le_trans hc hcM)) (le_trans hx (andP (hB i)).2)).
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
    (real_total_integrand H0) hH (fun i => (hInt i).1) hMeas hDom hLim.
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

End AdjointTestLimit.
