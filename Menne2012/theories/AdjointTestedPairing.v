(** Menne (2012), Lemma 7.8, p. 42.
    The adjoint estimate tested against an arbitrary compact test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity SymmetricForms CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureIntegralUP SummableRealFunctionUP MeasurableFunctionUP PartialFunctionBasic
  EllipticSystemForms.
From Menne2012 Require Import ConstantCoefficientSystem AdjointTestEnergy.
From Menne2012 Require Import AdjointReverseEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestedPairing.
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
Local Notation J := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem menne_7_8_adjoint_pairing_bound_from_approximations
    (a : X) (r M B d C b : R) (Q : A) (c K : R)
    (theta u : X -> Y) (Du Deta : X -> H) (F : (X -> Y) -> R) :
  let U := [set x : T | NX (x-a) < r] in
  let mu := measure_restrict Leb U in
  let D := @current_map_differential R m k U in
  let Int f z := is_measure_integral mu (real_total_integrand f) z%:E in
  measure_measurable Leb U -> 0 <= M -> 0 <= B -> 0 <= C ->
  menne_7_1_elliptic_coefficients c K Q ->
  menne_7_1_signed_weak_equation U Q Du F ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  is_measure_measurable_function Leb (partial_function_total (Deta : X -> TH)) ->
  Int (fun x => NH (Du x)) d ->
  measure_almost_everywhere mu [set x | NH (Deta x) <= M] ->
  measure_almost_everywhere mu [set x | NY (theta x) <= B] ->
  Int (fun x => J (theta x) (u x)) b ->
  (forall zeta t, is_elliptic_system_test U zeta -> 0 <= t ->
    (forall x, U x -> NH (D zeta x) <= t) -> `|F zeta| <= C*t) ->
  (forall zeta, is_elliptic_system_test U zeta -> exists q : R,
    Int (fun x => J (theta x) (zeta x)) q /\
    is_elliptic_energy U (fun _ => Q) Deta (D zeta) (-q)) ->
  (forall e : R, 0 < e -> exists (eta : X -> Y) (q : R),
    is_elliptic_system_test U eta /\
    norm_class_all_orders GX GY setT eta /\
    is_measure_integral Leb
      (real_total_integrand (fun z => NH (@current_map_differential R m k setT eta z-Deta z))) q%:E /\
    q < e /\
    forall z, U z -> NH (D eta z) <= M+e) ->
  (forall e : R, 0 < e -> exists (zeta : X -> Y) (e0 e1 : R),
    is_elliptic_system_test U zeta /\
    Int (fun x => NY (zeta x-u x)) e0 /\
    Int (fun x => NH (D zeta x-Du x)) e1 /\
    e0 < e /\ e1 < e) ->
  `|b| <= C*M.
Proof.
move=> U mu D Int hU hM hB hC hQ hEq hDu hDeta hNormDu hBoundD hBoundTheta
  hPairing hFbound hAdjoint hApproxEta hApproxU.
have [v [hv hVBound]] := @menne_7_8_adjoint_energy_from_approximations R m k
  a r M d C Q c K Du Deta F hU hM hC hQ hEq hDu hDeta hNormDu hFbound hApproxEta.
have ev := @menne_7_8_reverse_adjoint_test_limit R m k U hU
  Q c K M B b v theta u Du Deta hM hB hQ hBoundTheta hBoundD
  hPairing hv hAdjoint hApproxU.
by rewrite ev normrN in hVBound.
Qed.
End TestedPairing.
