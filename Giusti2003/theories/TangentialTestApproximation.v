(** Giusti (2003), Theorem 10.3, p. 352, (10.11).
    Apply the fixed tangential test construction to compact
    Sobolev approximants. Each test is smooth on the boundary
    patch, and its values and gradient converge in quadratic mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP NormClassOneUP
  NormRegularity DifferenceQuotientBasics CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  VectorDaniellHypotheses ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension
  NormHigherCurveDerivativeUP.
From Giusti2003 Require Import TangentialDifferenceTest TangentialGradientClosure.
From Giusti2003 Require Import TangentialPatchTest TangentialValueClosure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialTestApproximation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim0 a := (extended_order_limit (fun j => (a j)%:E) 0).
Local Notation MY f := (is_measure_measurable_function mu
  (partial_function_total (f : E -> real_norm_metric_space GY))).
Local Notation MH f := (is_measure_measurable_function mu
  (partial_function_total (f : E -> real_norm_metric_space GH))).
Local Notation differential f := (@current_map_differential R n.+1 k setT f).
Variables (e : X) (t : R).
Hypothesis hE : normal e = 0.
Hypotheses (hSepY : is_separable_normed_space GY) (hSepH : is_separable_normed_space GH).
Variables (zeta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hJ : is_norm_class_one_field NX NS setT zeta J)
  (hL : 0 <= L) (hZeta : forall x, `|zeta x| <= 1)
  (hBound : forall x q, `|J x q| <= L*NX q).
Local Notation d f := (difference_quotient_dir f e t).
Local Notation back f := (difference_quotient_dir f e (-t)).
Local Notation cut f := (fun x : X => (zeta x)^+2 *: f x).
Local Notation G v P := (fun x : X => (zeta x)^+2 *: P x+(2*zeta x)*:
  hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation test f := (giusti_10_3_tangential_test e zeta f t).

Theorem giusti_10_3_tangential_test_approximation (W K : set E) (u : X -> Y) (Du : X -> H)
    (u_j : nat -> X -> Y) (a b : nat -> R) :
  (forall x, W x -> norm_domain_interior NX W x) ->
  W `<=` U -> closed K ->
  (forall x, ~ K x -> zeta x = 0) ->
  (forall x, U x -> (K x \/ K (x+(-t)*:e)) -> W x) ->
  (forall j, is_elliptic_system_test U (u_j j)) -> norm_class_all_orders GX GS U zeta ->
  (forall j, MY (fun x => u_j j x-u x)) ->
  (forall j, MH (fun x => differential (u_j j) x-Du x)) ->
  (forall j, It (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, It (fun x => (NH (differential (u_j j) x-Du x))^+2) (b j)) ->
  (forall j, MY (fun x => cut (d (u_j j)) x-cut (d u) x)) ->
  (forall j, MH (fun x => G (d (u_j j)) (d (differential (u_j j))) x-G (d u) (d Du) x)) ->
  Lim0 a -> Lim0 b ->
  (forall j, is_elliptic_system_test W (test (u_j j))) /\
  exists a' b' : nat -> R,
    (forall j, It (fun x => (NY (test (u_j j) x-test u x))^+2) (a' j)) /\
    (forall j, It (fun x => (NH (differential (test (u_j j)) x-back (G (d u) (d Du)) x))^+2) (b' j)) /\
    Lim0 a' /\ Lim0 b'.
Proof.
move=> hW hWU hK hOff hInside hUj hz hu hD hA hB hCut hCutD hLA hLB.
split.
- move=> j; exact: (@giusti_10_3_tangential_smooth_test_on_patch R n k e t hE zeta
    W K (u_j j) hW hWU hK hOff hInside (hUj j) hz).
have hClass j : is_norm_class_one_field NX NY setT (u_j j) (differential (u_j j)).
  have hFull := (@elliptic_test_whole_extension R n.+1 k U (u_j j) (hUj j)).1.
  exact: (@current_map_differential_class_one_field R n.+1 k setT (u_j j) (hFull 1%N)).
have [a' [hA' hLA']] := @giusti_10_3_tangential_value_closure R n Y NY GY hSepY e t zeta hE hZeta
  u u_j a hu hA hCut hLA.
have [b' [hB' hLB']] := @giusti_10_3_tangential_gradient_closure R n k e t hE hSepY hSepH
  zeta J L hJ hL hZeta hBound u Du u_j (fun j => differential (u_j j)) a b
  hClass hu hD hA hB hCutD hLA hLB.
exists a',b'; exact: (conj hA' (conj hB' (conj hLA' hLB'))).
Qed.
End TangentialTestApproximation.
