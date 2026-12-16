(** Menne (2012), Lemma 7.8, p. 42.
    Contract and regularise the summable zero extension to obtain
    actual compact smooth tests with the adjoint gradient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  EuclideanOwnNormCompleteness EuclideanOwnNormSeparable NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  SmoothingKernelSealed SmoothingDilationSealed EllipticSystemForms.
From Menne2012 Require Import AdjointContractionGradient AdjointBoundedGradientTests AdjointTestApproximation.
From Menne2012 Require Import AdjointLoneDensity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SummableTests.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation TY := (real_norm_metric_space GY).
Local Notation TH := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation family := (@SmoothingDilation.value R m phi).

Theorem menne_7_8_summable_adjoint_test_approximation
    (a : X) (r M b d : R) (u : X -> Y) (Du : X -> H) :
  0 < r -> 0 <= M ->
  (forall z, r < NX (z-a) -> u z = 0) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  Int (fun z => NY (u z)) b -> Int (fun z => NH (Du z)) d ->
  menne_adjoint_has_weak_gradient u Du ->
  measure_almost_everywhere Leb [set z | NH (Du z) <= M] ->
  let U := [set z | NX (z-a) < r] in
  forall e : R, 0 < e -> exists (theta : X -> Y) (a0 a1 : R),
    is_elliptic_system_test U theta /\
    norm_class_all_orders GX GY setT theta /\
    Int (fun z => NY (theta z-u z)) a0 /\
    Int (fun z => NH (@current_map_differential R m k setT theta z-Du z)) a1 /\
    a0 < e /\ a1 < e /\
    forall z, U z -> NH (@current_map_differential R m k U theta z) <= M+e.
Proof.
move=> hr hM hOff hu hDu hb hd hWeak hBound.
have [hHC hHS] := @menne_adjoint_hom_space R m k.
have hApprox := @menne_7_8_compact_lipschitz_lone_dense R m Y NY GY a u b
  (@euclidean_own_norm_complete R k) (@euclidean_own_norm_separable R k) hu hb.
have hDApprox := @menne_7_8_compact_lipschitz_lone_dense R m H NH GH a Du d hHC hHS hDu hd.
exact: (@menne_7_8_adjoint_test_approximation R m k a r M b d u Du phi family
  hr hM hOff hu hDu hb hd hWeak hBound hApprox hDApprox
  (@SmoothingKernel.laws R m) (@SmoothingDilation.laws R m phi)).
Qed.
End SummableTests.
