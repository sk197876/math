(** MK2, Definition 6.2(a,b), p. 16. The signed subset actions
    for the nonlinear differential and the symmetric field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP CurrentMapDifferential
  ContinuousMultilinearOne ContinuousMultilinearSealed
  SmoothCompactSet SmoothTestSpaces Distributions
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureSubsetIntegral
  RestrictedAlmostEverywhere RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAlmostEquality
  MeasurableFunctionUP MeasurableAlmostModification PartialFunctionUP
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  EllipticSystemForms SymmetricForms Bilinear.
From MK2 Require Import EllipticOperators EllipticActionContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EllipticActionExistence.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation hE := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation jets := (@distribution_smooth_derivatives R X Y NX NY GX GY U hU).
Local Notation jet theta x := (jets 1%N x (smooth_test_inclusion hE theta)).
Local Notation grad' theta x := (@continuous_multilinear_one_evaluation R X Y
  (@ContinuousMultilinear.space R 1 X Y NX NY GX GY) NX NY
  (@ContinuousMultilinear.evaluation R 1 X Y NX NY GX GY)
  (@ContinuousMultilinear.norm R 1 X Y NX NY GX GY)
  (@ContinuousMultilinear.laws R 1 X Y NX NY GX GY) (jet theta x)).
Variable D : set T.
Hypothesis hD : measure_measurable Leb (D `&` U).
Local Notation mu := (measure_restrict Leb (D `&` U)).
Local Notation local_bound W := (forall K : smooth_compact_set GX U, exists a : R,
  is_measure_integral mu (real_total_integrand (total_scalar_cutoff (smooth_compact_carrier K) W)) a%:E).

(** Place the action on the printed set D intersect U and identify
    the jet with the differential on the original test domain. *)
Theorem mk2_6_2_flux_action_exists (F : X -> Hom H R^o) (W : X -> R) :
  (forall x, 0 <= W x) ->
  (forall x t, `|F x t| <= W x * NH t) ->
  (forall theta, is_measure_measurable_function mu
    (real_total_integrand (fun x : T => - F x (grad theta x)))) ->
  local_bound W ->
  exists S : DD, forall theta, is_measure_subset_integral Leb (D `&` U)
    (real_total_integrand (fun x : T => F x (grad theta x))) (- value S theta)%:E.
Proof.
move=> hW0 hW hMeas hLocal.
have hLeb := @euclidean_lebesgue_is_measure R m.
have hm := measure_restrict_is_measure hLeb (D `&` U).
pose f theta := fun x : T => - F x (grad theta x).
pose g theta := fun x : T => - F x (grad' theta x).
have hEq theta : measure_almost_equal mu (real_total_integrand (f theta)) (real_total_integrand (g theta)).
  apply/(restricted_almost_everywhere_iff Leb (D `&` U)).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb)).
  move=> x _ [_ hx].
  exists (f theta x)%:E; split; first by rewrite real_total_integrand_graph.
  have e : grad' theta x = grad theta x := @mk2_6_2_test_gradient_value R m k U hU theta x hx.
  by rewrite real_total_integrand_graph /f /g e.
have hG theta : is_measure_measurable_function mu (real_total_integrand (g theta)).
  exact: (measurable_function_almost_equal hm (hMeas theta) (hEq theta)).
have [S hS] := @mk2_6_2_distribution_from_gradient_pairing R m k U hU mu F W
  hm hW0 hW hG hLocal.
exists S=> theta.
have hI : is_measure_integral mu (real_total_integrand (f theta)) (value S theta)%:E.
  apply: (measure_integral_almost_equal hm (hS theta)).
  exact: (@measure_almost_equal_sym R T _ mu _ _ (hEq theta)).
have hScale := @real_total_integral_scale R T mu hm (f theta) _ (-1) hI.
have eq' : (fun x => -1 * f theta x) = fun x : T => F x (grad theta x).
  by apply: funext=> x; rewrite /f mulN1r opprK.
rewrite eq' mulN1r in hScale.
exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb (D `&` U) _ _ hD).1 hScale).
Qed.

(** The covector in Definition 6.2(a) is the original differential
    evaluated at the weak gradient. *)
Corollary mk2_6_2_L_exists (dF : H -> Hom H R^o) (Du : X -> H) (W : X -> R) :
  (forall x, 0 <= W x) ->
  (forall x t, `|dF (Du x) t| <= W x * NH t) ->
  (forall theta, is_measure_measurable_function mu
    (real_total_integrand (fun x : T => - dF (Du x) (grad theta x)))) ->
  local_bound W ->
  exists S : DD, @mk2_6_2_L_action R m k U hU D dF Du S.
Proof. exact: (@mk2_6_2_flux_action_exists (fun x => dF (Du x)) W). Qed.

(** The covector in Definition 6.2(b) is the symmetric form with
    the weak gradient inserted in one slot. *)
Corollary mk2_6_2_T_exists (A : X -> S_m H R^o 2) (Du : X -> H) (W : X -> R) :
  (forall x, 0 <= W x) ->
  (forall x t, `|elliptic_form_value (A x) t (Du x)| <= W x * NH t) ->
  (forall theta, is_measure_measurable_function mu
    (real_total_integrand (fun x : T => - elliptic_form_value (A x) (grad theta x) (Du x)))) ->
  local_bound W ->
  exists S : DD, @mk2_6_2_T_action R m k U hU D A Du S.
Proof.
move=> hW0 hW hMeas hLoc.
pose field x (t : H) := (elliptic_form_value (A x) t (Du x) : R^o).
have hLin x : linear (field x).
  by move=> a s t; rewrite /field (bilDl (elliptic_form_symmetric_bilinear (A x)).1)
    (bilZl (elliptic_form_symmetric_bilinear (A x)).1).
pose F x := @HomMap R H R^o (field x) (introT (asboolP _) (hLin x)).
exact: (@mk2_6_2_flux_action_exists F W hW0 hW hMeas hLoc).
Qed.
End EllipticActionExistence.
