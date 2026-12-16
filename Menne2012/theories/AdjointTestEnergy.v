(** Menne (2012), Lemma 7.8, p. 42.
    Use the constructed sequence of smooth tests in the mixed
    energy with the adjoint solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity SymmetricForms CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic ScalarNormExtendedEmbedding
  ExtendedRealOrderTopology RestrictedFunctionMeasurability
  NormBoundedBilinearUP Bilinear BilinearNegation MeasurableBoundedBilinearProduct
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits EllipticSystemForms.
From Menne2012 Require Import ConstantCoefficientSystem AdjointTestLimit
  AdjointBoundedGradientTests.
From Menne2012 Require Import AdjointTestSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointTestEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (real_norm_metric_space GH).
Local Notation S := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Lemma menne_adjoint_energy_measurable (a : A) (c K : R) (u v : X -> H) :
  menne_7_1_elliptic_coefficients c K a ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TH)) ->
  is_measure_measurable_function Leb (partial_function_total (v : X -> TH)) ->
  is_measure_measurable_function Leb (real_total_integrand (fun x => elliptic_form_value a (u x) (v x))).
Proof.
move=> ha hu hv.
have [_ _ hcK _ [hc _]] := ha.
have hB : norm_bounded_bilinear NH NH (fun z : R^o => `|z|) (elliptic_form_value a).
  split; first exact: (elliptic_form_symmetric_bilinear a).1.
  exists K; split; first exact: ltW (lt_le_trans hc hcK).
  by move=> p q; rewrite mulrA; exact: menne_7_1_bilinear_bound ha p q.
have [_ hSep] := @menne_adjoint_hom_space R m k.
have h := @measurable_bounded_bilinear_product R X H H R^o NH NH
  (fun z : R^o => `|z|) GH GH GS Leb hLeb _ hB u v hSep hSep hu hv.
have h' := @measurable_total_borel_postcomposition R X S (extended_real_line R)
  Leb hLeb (fun x => (elliptic_form_value a (u x) (v x) : S))
  (fun z : S => (z%:E : extended_real_line R)) h
  (continuous_borel_function (@scalar_norm_extended_embedding_continuous R)).
apply: (measurable_function_graph_equivalent _ h')=> x z.
by rewrite real_total_integrand_graph.
Qed.

Theorem menne_7_8_adjoint_energy_from_approximations
    (a : X) (r M d C : R) (Q : A) (c K : R)
    (Du Deta : X -> H) (F : (X -> Y) -> R) :
  let U := [set x : T | NX (x-a) < r] in
  let mu := measure_restrict Leb U in
  measure_measurable Leb U -> 0 <= M -> 0 <= C ->
  menne_7_1_elliptic_coefficients c K Q ->
  menne_7_1_signed_weak_equation U Q Du F ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  is_measure_measurable_function Leb (partial_function_total (Deta : X -> TH)) ->
  is_measure_integral mu (real_total_integrand (fun x => NH (Du x))) d%:E ->
  (forall theta b, is_elliptic_system_test U theta -> 0 <= b ->
    (forall x, U x -> NH (@current_map_differential R m k U theta x) <= b) ->
    `|F theta| <= C*b) ->
  (forall e : R, 0 < e -> exists (theta : X -> Y) (q : R),
    is_elliptic_system_test U theta /\
    norm_class_all_orders GX GY setT theta /\
    Int (fun z => NH (@current_map_differential R m k setT theta z-Deta z)) q /\
    q < e /\
    forall z, U z -> NH (@current_map_differential R m k U theta z) <= M+e) ->
  exists v : R, is_elliptic_energy U (fun _ => Q) Deta Du v /\ `|v| <= C*M.
Proof.
move=> U mu hU hM hC hQ hEq hDu hDeta hInt hNorm hApprox.
have [eta [B [hTest [hB [hGrad [hBLim hErr]]]]]] :=
  @menne_7_8_adjoint_test_sequence R m k a r M Deta hM hApprox.
have hm := measure_restrict_is_measure hLeb U.
pose D i := @current_map_differential R m k U (eta i).
pose pairing i x := elliptic_form_value Q (D i x) (Du x).
pose target x := elliptic_form_value Q (Deta x) (Du x).
have hMeas : is_measure_measurable_function mu (real_total_integrand target).
  exact: (@measurable_function_for_restricted_measure R X (extended_real_line R) Leb hLeb U
    (real_total_integrand target) (menne_adjoint_energy_measurable hQ hDeta hDu)).
have hConv : measure_almost_everywhere mu
    [set x | extended_order_limit (fun i => (pairing i x)%:E) (target x)%:E].
  apply: (measure_almost_everywhere_mono hm _ hErr)=> x hx.
  have hErrX : extended_order_limit (fun i => (NH (D i x-Deta x))%:E) 0 := hx.
  have he := real_scalar_order_limit (K*NH (Du x)) hErrX.
  rewrite mulr0 in he.
  apply: (@real_integral_error_comparison_limit R (fun i => pairing i x)
    (fun i => K*NH (Du x)*NH (D i x-Deta x)) (target x))=> // i.
  have h := menne_7_1_bilinear_bound hQ (D i x-Deta x) (Du x).
  rewrite /pairing /target -(bilBl (elliptic_form_symmetric_bilinear Q).1).
  by rewrite mulrAC.
have hUae := @measure_restrict_outside_null R T Leb hLeb U (~` U) (fun x hx=> hx).
have hBound i : measure_almost_everywhere mu [set x | NH (D i x) <= B i].
  apply: (measure_almost_everywhere_mono hm _ hUae)=> x hx.
  exact: hGrad i x hx.
have hTbound i : `|F (eta i)| <= C*B i.
  exact: (hNorm (eta i) (B i) (hTest i) (andP (hB i)).1 (hGrad i)).
exact: (@menne_7_8_adjoint_test_limit R m k U Q c K Du Deta F eta d (M+1) C M B
  hU hQ hEq hTest hInt hB hBound hTbound hBLim hMeas hConv).
Qed.
End AdjointTestEnergy.
